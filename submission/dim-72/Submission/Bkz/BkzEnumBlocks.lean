import Submission.Bkz.BkzEnumWeights

/-!
# RV64IM Execution Proof for BKZ Schnorr–Euchner Enumeration (`blk03..blk15`)

Proves exact RV64IM execution of the complete BKZ block enumeration routine
(`IDX_COMPUTE_WEIGHTS = 3619` → `IDX_INSERT_COPY_NEG = 4676` when `SLOT_FOUND = 1`
or `IDX_NO_IMPROVE = 5103` when `SLOT_FOUND = 0`), establishing:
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
  have hs0_cases := s0_rv_cases D C
  have hs0_sq : s0 * s0 = 1 := by dsimp only [s0]; rcases hs0_cases with h | h <;> rw [h] <;> norm_num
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
    have hsabs : |s0| = 1 := by dsimp only [s0]; rcases hs0_cases with h | h <;> rw [h] <;> norm_num
    rw [hsabs, one_mul, abs_of_nonneg (by nlinarith [Nat.cast_nonneg (α := Int) (m / 2)])]
  · simp only [he, ↓reduceIte]
    have hrew : D * (z0_rv D C + (((m / 2 + 1 : Nat) : Int)) * s0) + C =
        s0 * ((((m / 2 + 1 : Nat) : Int)) * D - ρ) := by
      have : D * (z0_rv D C + (((m / 2 + 1 : Nat) : Int)) * s0) + C = r + (((m / 2 + 1 : Nat) : Int)) * D * s0 := by
        dsimp only [r]; ring
      rw [this, hr_eq]; ring
    rw [hrew, abs_mul]
    have hsabs : |s0| = 1 := by dsimp only [s0]; rcases hs0_cases with h | h <;> rw [h] <;> norm_num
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

theorem levelBranchBound_99_pos (u : Nat) : 1 ≤ levelBranchBound (50 / 37) u := by
  unfold levelBranchBound; omega

theorem levelBranchBound_99_lt_pow20 {u : Nat} (hu : u < 72) :
    levelBranchBound (50 / 37) u < 2 ^ 20 := by
  unfold levelBranchBound
  have hnum : ((50 : Rat) / 37).num.toNat = 50 := by norm_num
  have hden : ((50 : Rat) / 37).den = 37 := by norm_num
  rw [hnum, hden]
  have h50_le : ∀ n : Nat, 50 ^ n ≤ 2 ^ ((n + 1) / 2) * 37 ^ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => decide
      | 1 => decide
      | m + 2 =>
        have hstep := ih m (by omega)
        have h2 : 50 ^ 2 ≤ 2 * 37 ^ 2 := by decide
        have hexp : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
        rw [hexp, pow_add, pow_add, pow_add]
        calc 50 ^ m * 50 ^ 2 ≤ (2 ^ ((m + 1) / 2) * 37 ^ m) * (2 * 37 ^ 2) :=
              Nat.mul_le_mul hstep h2
          _ = 2 ^ ((m + 1) / 2) * 2 ^ 1 * (37 ^ m * 37 ^ 2) := by ring
  have hdiv : 4 * 50 ^ u / 37 ^ u ≤ 4 * 2 ^ ((u + 1) / 2) := by
    rw [Nat.div_le_iff_le_mul_add_pred (pow_pos (by decide : 0 < 37) u)]
    calc 4 * 50 ^ u ≤ 4 * (2 ^ ((u + 1) / 2) * 37 ^ u) := Nat.mul_le_mul_left 4 (h50_le u)
      _ = 37 ^ u * (4 * 2 ^ ((u + 1) / 2)) := by ring
      _ ≤ 37 ^ u * (4 * 2 ^ ((u + 1) / 2)) + (37 ^ u - 1) := Nat.le_add_right _ _
  have hlt : 4 * 50 ^ u / 37 ^ u < (2 ^ 20 - 1) * (2 ^ 20 - 1) := by
    have hp : 2 ^ ((u + 1) / 2) ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsq : Nat.sqrt (4 * 50 ^ u / 37 ^ u) < 2 ^ 20 - 1 := Nat.sqrt_lt'.mpr hlt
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
    have hb : 1 ≤ levelBranchBound α m := by unfold levelBranchBound; omega
    have hm : maxEnumNodes α m ≤ levelBranchBound α m * maxEnumNodes α m :=
      Nat.le_mul_of_pos_left _ hb
    show maxEnumNodes α r₁ ≤ 1 + levelBranchBound α m * maxEnumNodes α m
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

private lemma sum_three_halves_pow (n : Nat) :
    ∑ j ∈ Finset.range n, ((3 : ℝ) / 2) ^ j = 2 * (((3 : ℝ) / 2) ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma enumCoordBound_eq_prod (s : Nat) :
    (3 / 2 : ℝ) ^ (s - 1) * Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (s - 1)) =
      enumCoordBound s (50 / 37) := by
  unfold enumCoordBound
  have hsq_pow : ∀ (x : ℝ) (n : Nat), 0 ≤ x → Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
    intro x n hx
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih]
  rw [mul_pow, hsq_pow _ _ (by norm_num)]
  norm_num

theorem enumCoordBound_99_lt_two_pow_57 {s : Nat} (hs : s ≤ 72) :
    enumCoordBound s (50 / 37 : ℝ) < (2 : ℝ) ^ 57 := by
  have hsq : (enumCoordBound s (50 / 37 : ℝ)) ^ 2 < ((2 : ℝ) ^ 57) ^ 2 := by
    unfold enumCoordBound
    rw [← pow_mul, mul_comm (s - 1) 2, pow_mul, mul_pow, Real.sq_sqrt (by norm_num)]
    have hbase : (3 / 2 : ℝ) ^ 2 * (50 / 37 : ℝ) = 225 / 74 := by norm_num
    rw [hbase]
    have hpow2 : (225 / 74 : ℝ) ^ (s - 1) ≤ (225 / 74 : ℝ) ^ 71 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hnum : (225 / 74 : ℝ) ^ 71 < ((2 : ℝ) ^ 57) ^ 2 := by norm_num
    exact hpow2.trans_lt hnum
  have hnn : 0 ≤ enumCoordBound s (50 / 37 : ℝ) := by unfold enumCoordBound; positivity
  nlinarith

def TailCoordGeom (s : Nat) (z : Fin s → Int) (u : Nat) : Prop :=
  ∀ t : Fin s, u < t.val →
    |(z t : ℝ)| ≤ (3 / 2 : ℝ) ^ (s - 1 - t.val) *
      Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (s - 1))

theorem suffix_coord_geom_bound {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (r : Nat) (z : Fin (stop - pos) → Int)
    (hsuf : rvSuffixNorm sState pos stop ctx.stopLe r z ≤
      rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop))
    (u : Fin (stop - pos)) (hu : r ≤ u.val) :
    |(z u : ℝ)| ≤ (3 / 2 : ℝ) ^ (stop - pos - 1 - u.val) *
      Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1)) := by
  have hs_ge2 := ctx.s_ge_two
  have htel := rvTelFactor_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
  have hsuf_block : suffixClearedNorm sState pos stop ctx.stopLe r z ≤
      blockWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
        (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 := by
    rw [← rvTelFactor_mul_rvSuffixNorm, ← rvTelFactor_mul_rvWeight, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hsuf htel.le
    rw [rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop (by omega) ctx.stopLe] at hmul
    exact hmul
  have hcb := suffix_coord_bound sState ctx.boundary.valid ctx.boundary.independent
    (δ := 99 / 100) (by norm_num) (by norm_num) ctx.reduced pos stop (by omega) ctx.stopLe r z hsuf_block u hu
  have hα_eq : (((1 : Rat) / ((99 : Rat) / 100 - 1 / 4) : Rat) : ℝ) = ((50 / 37 : Rat) : ℝ) := by norm_num
  rwa [hα_eq] at hcb

theorem tailCoordGeom_lt_two_pow_57 {s : Nat} (hs : s ≤ 72) {z : Fin s → Int} {u : Nat}
    (hz : TailCoordGeom s z u) (t : Fin s) (ht : u < t.val) :
    |z t| < (2 : Int) ^ 57 := by
  have hcb := hz t ht
  have hpow_le : (3 / 2 : ℝ) ^ (s - 1 - t.val) ≤ (3 / 2 : ℝ) ^ (s - 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hlt_real : |(z t : ℝ)| < (2 : ℝ) ^ 57 :=
    (hcb.trans ((mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)).trans_eq
      (enumCoordBound_eq_prod s))).trans_lt (enumCoordBound_99_lt_two_pow_57 hs)
  have hcast : ((|z t| : Int) : ℝ) < (((2 : Int) ^ 57 : Int) : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hlt_real
  exact_mod_cast hcast

theorem suffix_coord_sum_lt_two_pow_59 {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hβ72 : cfg.beta ≤ 72)
    (z : Fin (stop - pos) → Int)
    (hsuf : rvSuffixNorm sState pos stop ctx.stopLe 0 z ≤
      rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop)) :
    ∑ u : Fin (stop - pos), (z u).natAbs < 2 ^ 59 := by
  let s := stop - pos
  have hs_ge2 := ctx.s_ge_two
  have hs_le72 : s ≤ 72 := le_trans ctx.sLe hβ72
  let K : ℝ := Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (s - 1))
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hsum_real : (∑ u : Fin s, ((z u).natAbs : ℝ)) < (2 : ℝ) ^ 59 := by
    have hpt : ∀ u : Fin s, ((z u).natAbs : ℝ) ≤ ((3 : ℝ) / 2) ^ (s - 1 - u.val) * K := fun u => by
      have hcb := suffix_coord_geom_bound ctx 0 z hsuf u (Nat.zero_le _)
      have habs : ((z u).natAbs : ℝ) = |(z u : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs]; exact hcb
    have hinj : Set.InjOn (fun u : Fin s => s - 1 - u.val) ((Finset.univ : Finset (Fin s)) : Set (Fin s)) := by
      intro a _ b _ h; dsimp only at h; exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    have himg : Finset.image (fun u : Fin s => s - 1 - u.val) Finset.univ ⊆ Finset.range s := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
      exact Finset.mem_range.mpr (by have := u.isLt; omega)
    have hgeom : ∑ u : Fin s, ((3 : ℝ) / 2) ^ (s - 1 - u.val) ≤ 3 * ((3 : ℝ) / 2) ^ (s - 1) := by
      calc ∑ u : Fin s, ((3 : ℝ) / 2) ^ (s - 1 - u.val)
          = ∑ j ∈ Finset.image (fun u : Fin s => s - 1 - u.val) Finset.univ, ((3 : ℝ) / 2) ^ j :=
            (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ j ∈ Finset.range s, ((3 : ℝ) / 2) ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
        _ = 2 * (((3 : ℝ) / 2) ^ s - 1) := sum_three_halves_pow s
        _ ≤ 2 * ((3 : ℝ) / 2) ^ s := by linarith
        _ = 3 * ((3 : ℝ) / 2) ^ (s - 1) := by
            have hs_eq : s = (s - 1) + 1 := by omega
            conv_lhs => rw [hs_eq, pow_succ]
            ring
    calc ∑ u : Fin s, ((z u).natAbs : ℝ)
        ≤ ∑ u : Fin s, (((3 : ℝ) / 2) ^ (s - 1 - u.val) * K) := Finset.sum_le_sum fun u _ => hpt u
      _ = (∑ u : Fin s, ((3 : ℝ) / 2) ^ (s - 1 - u.val)) * K := (Finset.sum_mul _ _ _).symm
      _ ≤ (3 * ((3 : ℝ) / 2) ^ (s - 1)) * K := mul_le_mul_of_nonneg_right hgeom hK_nn
      _ = 3 * enumCoordBound s (50 / 37) := by rw [← enumCoordBound_eq_prod s]; ring
      _ < 3 * (2 : ℝ) ^ 57 := by linarith [enumCoordBound_99_lt_two_pow_57 hs_le72]
      _ < (2 : ℝ) ^ 59 := by norm_num
  have hcast : ((∑ u : Fin s, (z u).natAbs : Nat) : ℝ) < ((2 ^ 59 : Nat) : ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using hsum_real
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
    (hβ72 : cfg.beta ≤ 72)
    (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) (r : Nat)
    (hz : TailCoordGeom (stop - pos) z u.val) :
    2 * |partialTailSum sState pos stop ctx.stopLe z u r| ≤
      (2 : Int) ^ 58 * blockD1 sState pos stop ctx.stopLe u := by
  let s := stop - pos
  have hs_le72 : s ≤ 72 := le_trans ctx.sLe hβ72
  let S := Finset.univ.filter (fun t : Fin s => u.val < t.val ∧ t.val < r)
  have hD_pos := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe u
  have hsum : 2 * |partialTailSum sState pos stop ctx.stopLe z u r| ≤
      (∑ t ∈ S, |z t|) * blockD1 sState pos stop ctx.stopLe u := by
    calc 2 * |partialTailSum sState pos stop ctx.stopLe z u r|
        ≤ 2 * ∑ t ∈ S, |blockNu sState pos stop ctx.stopLe t u * z t| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ = ∑ t ∈ S, 2 * |blockNu sState pos stop ctx.stopLe t u| * |z t| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; rw [abs_mul]; ring
      _ ≤ ∑ t ∈ S, blockD1 sState pos stop ctx.stopLe u * |z t| := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hgt : u.val < t.val := (Finset.mem_filter.mp ht).2.1
          have hν := nu_abs_le_half_det ctx.boundary ctx.reduced ⟨pos + t.val, by have := ctx.stopLe; omega⟩
            ⟨pos + u.val, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
          exact mul_le_mul_of_nonneg_right hν (abs_nonneg _)
      _ = (∑ t ∈ S, |z t|) * blockD1 sState pos stop ctx.stopLe u := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hsum_z_real : (∑ t ∈ S, |(z t : ℝ)|) < (2 : ℝ) ^ 58 := by
    let K : ℝ := Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (s - 1))
    have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
    have hinj : Set.InjOn (fun t : Fin s => s - 1 - t.val) (S : Set (Fin s)) := by
      intro a _ b _ h; dsimp only at h; exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    have himg : Finset.image (fun t : Fin s => s - 1 - t.val) S ⊆ Finset.range (s - 1) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
      have hgt : u.val < t.val := (Finset.mem_filter.mp ht).2.1
      exact Finset.mem_range.mpr (by have := t.isLt; omega)
    have hgeom : ∑ t ∈ S, ((3 : ℝ) / 2) ^ (s - 1 - t.val) ≤ 2 * ((3 : ℝ) / 2) ^ (s - 1) := by
      calc ∑ t ∈ S, ((3 : ℝ) / 2) ^ (s - 1 - t.val)
          = ∑ j ∈ Finset.image (fun t : Fin s => s - 1 - t.val) S, ((3 : ℝ) / 2) ^ j :=
            (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ j ∈ Finset.range (s - 1), ((3 : ℝ) / 2) ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
        _ = 2 * (((3 : ℝ) / 2) ^ (s - 1) - 1) := sum_three_halves_pow (s - 1)
        _ ≤ 2 * ((3 : ℝ) / 2) ^ (s - 1) := by linarith
    calc ∑ t ∈ S, |(z t : ℝ)|
        ≤ ∑ t ∈ S, (((3 : ℝ) / 2) ^ (s - 1 - t.val) * K) :=
          Finset.sum_le_sum fun t ht => hz t (Finset.mem_filter.mp ht).2.1
      _ = (∑ t ∈ S, ((3 : ℝ) / 2) ^ (s - 1 - t.val)) * K := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * ((3 : ℝ) / 2) ^ (s - 1)) * K := mul_le_mul_of_nonneg_right hgeom hK_nn
      _ = 2 * enumCoordBound s (50 / 37) := by rw [← enumCoordBound_eq_prod s]; ring
      _ < 2 * (2 : ℝ) ^ 57 := by linarith [enumCoordBound_99_lt_two_pow_57 hs_le72]
      _ = (2 : ℝ) ^ 58 := by norm_num
  have hsum_z : (∑ t ∈ S, |z t|) ≤ (2 : Int) ^ 58 := by
    have hcast : ((∑ t ∈ S, |z t| : Int) : ℝ) < (((2 : Int) ^ 58 : Int) : ℝ) := by
      simpa only [Int.cast_sum, Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hsum_z_real
    have hlt : (∑ t ∈ S, |z t|) < (2 : Int) ^ 58 := by exact_mod_cast hcast
    exact hlt.le
  exact hsum.trans (mul_le_mul_of_nonneg_right hsum_z hD_pos.le)

theorem partialTailSum_natAbs_lt {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hβ72 : cfg.beta ≤ 72)
    (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) (r : Nat)
    (hz : TailCoordGeom (stop - pos) z u.val) :
    (partialTailSum sState pos stop ctx.stopLe z u r).natAbs <
      2 ^ (32 * (detLimbAt cfg.maxDim (pos + u.val + 1) + 2)) := by
  have h1 := partialTailSum_abs_bound ctx hβ72 z u r hz
  have hD_lt := det_natAbs_lt_limbAt ctx.cfgValid.2.1 ctx.kLe ctx.boundary ctx.detPow ⟨pos + u.val + 1, by have := ctx.stopLe; omega⟩
  have hD_pos := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe u
  let L := detLimbAt cfg.maxDim (pos + u.val + 1)
  have hD_int : blockD1 sState pos stop ctx.stopLe u < (2 : Int) ^ (32 * L) := by
    unfold blockD1
    have hcast : (((sState.d.get ⟨pos + u.val + 1, by have := ctx.stopLe; omega⟩ : Int)).natAbs : Int) <
        ((2 ^ (32 * L) : Nat) : Int) := by exact_mod_cast hD_lt
    rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast; exact hcast
  have habs_lt : |partialTailSum sState pos stop ctx.stopLe z u r| <
      (2 : Int) ^ 64 * (2 : Int) ^ (32 * L) := by
    have hmul : (2 : Int) ^ 57 * blockD1 sState pos stop ctx.stopLe u <
        (2 : Int) ^ 64 * (2 : Int) ^ (32 * L) := by
      have hc : (2 : Int) ^ 57 < (2 : Int) ^ 64 := by norm_num
      exact mul_lt_mul'' hc hD_int (by positivity) hD_pos.le
    omega
  rw [← pow_add] at habs_lt
  have hexp : 64 + 32 * L = 32 * (L + 2) := by ring
  rw [hexp, Int.abs_eq_natAbs] at habs_lt
  exact_mod_cast habs_lt

theorem z0_rv_abs_le_pow58 {D C : Int} (hD : 0 < D)
    (hC : 2 * |C| ≤ (2 : Int) ^ 58 * D) :
    |z0_rv D C| < (2 : Int) ^ 58 := by
  have hb := z0_rv_bounds hD C
  have h2D : 2 * D * |z0_rv D C| = |2 * (D * z0_rv D C)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2), abs_of_pos hD]; ring
  have htri : |2 * (D * z0_rv D C)| ≤ |2 * (D * z0_rv D C + C)| + 2 * |C| := by
    have h1 := abs_sub (2 * (D * z0_rv D C + C)) (2 * C)
    have h2 : 2 * (D * z0_rv D C + C) - 2 * C = 2 * (D * z0_rv D C) := by ring
    have h3 : |2 * C| = 2 * |C| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)]
    rw [h2, h3] at h1; exact h1
  have hr : |2 * (D * z0_rv D C + C)| ≤ D := abs_le.mpr ⟨by omega, hb.2⟩
  have htot : 2 * D * |z0_rv D C| < 2 * D * (2 : Int) ^ 58 := by
    have : 1 + (2 : Int) ^ 58 < 2 * (2 : Int) ^ 58 := by norm_num
    nlinarith
  exact lt_of_mul_lt_mul_left htot (by omega)

/-! ### Signed-64 Two's-Complement Exactness Helpers -/

theorem bv_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  rw [BitVec.ofInt_add]

theorem bv_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  have h : BitVec.ofInt 64 (a - b) + BitVec.ofInt 64 b = BitVec.ofInt 64 a := by
    rw [← BitVec.ofInt_add, sub_add_cancel]
  exact eq_sub_of_add_eq h |>.symm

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
  · rw [ite_eq_left hneg]
    have hmod : (x % ((2 ^ 64 : Nat) : Int)).toNat = (2 ^ 64 : Nat) - x.natAbs := by omega
    rw [hmod]
    have hlt : x.natAbs < 2 ^ 63 := by omega
    have hsh : ((2 ^ 64 - x.natAbs) >>> 63) = 1 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [hsh]; rfl
  · rw [ite_eq_right hneg]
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

/-! ### Block 6: `blk06_enumEnter` (`3905..3949`) -/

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
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3907) (by unfold IDX_ENUM_ENTER; rfl)
  have ⟨p1, _⟩ := hslices.seq_cons_eq (next := 3909) (by rw [len_gateEq])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3905) (by omega)
    .x21 (by decide) (by unfold SLOT_TOP_NZ; omega) p0.head s0 hpc h29 ctx.acc
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3906) (by omega)
    .x22 (by decide) (by unfold SLOT_S; omega) p0.tail.head s1 hpc1 h1_29 ctx.acc
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 topNz := (hr2 .x21 (by decide)).trans (hr1_21.trans htopSlot)
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 (stop - pos) := hr2_22.trans ((congrFun hm0 _).trans hsSlot)
  have hne : s2.getReg .x21 ≠ s2.getReg .x22 := by
    rw [h2_21, h2_22]; intro heq
    have hv := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.beta_le_256; omega)] at hv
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
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3907) (by unfold IDX_ENUM_ENTER; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3909) (by rw [len_gateEq])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3910) rfl
  have ⟨p3, _⟩ := hslices.seq_cons_eq (next := 3912) (by rw [len_gateNe])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3905) (by omega)
    .x21 (by decide) (by unfold SLOT_TOP_NZ; omega) p0.head s0 hpc h29 ctx.acc
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3906) (by omega)
    .x22 (by decide) (by unfold SLOT_S; omega) p0.tail.head s1 hpc1 h1_29 ctx.acc
  have heq : s2.getReg .x21 = s2.getReg .x22 :=
    ((hr2 .x21 (by decide)).trans (hr1_21.trans htopSlot)).trans (hr2_22.trans ((congrFun hm0 _).trans hsSlot)).symm
  obtain ⟨s3, gs1, hc2, hgs1, hpc3, hm2, hr3⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_ENTER_ZIGZAG; omega) .x21 .x22 p1 s2 hpc2
  simp only [heq, ↓reduceIte] at hgs1 hpc3; subst hgs1
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans ((hr2 .x29 (by decide)).trans h1_29)
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  obtain ⟨s4, hc3, hpc4, hm3, hr4_21, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3909) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p2.head s3 hpc3 h3_29 ctx.acc
  have h4_eq0 : s4.getReg .x21 = s4.getReg .x0 :=
    (hr4_21.trans ((congrFun hm03 _).trans huSlot)).trans (getReg_x0 s4).symm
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
  have _hβ256 := ctx.beta_le_256
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3907) (by unfold IDX_ENUM_ENTER; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3909) (by rw [len_gateEq])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3910) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 3912) (by rw [len_gateNe])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 3920) (by rw [len_loadWordAddrReg])
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 3921) rfl
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 3929) (by rw [len_loadWordAddrReg])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 3930) rfl
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 3943) (by rw [len_loadCellPtrReg])
  have ⟨p9, _⟩ := hslices.seq_cons_eq (next := 3949) rfl
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3905) (by omega)
    .x21 (by decide) (by unfold SLOT_TOP_NZ; omega) p0.head s0 hpc h29 ctx.acc
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3906) (by omega)
    .x22 (by decide) (by unfold SLOT_S; omega) p0.tail.head s1 hpc1 h1_29 ctx.acc
  have heq : s2.getReg .x21 = s2.getReg .x22 :=
    ((hr2 .x21 (by decide)).trans (hr1_21.trans htopSlot)).trans (hr2_22.trans ((congrFun hm0 _).trans hsSlot)).symm
  obtain ⟨s3, gs1, hc2, hgs1, hpc3, hm2, hr3⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_ENTER_ZIGZAG; omega) .x21 .x22 p1 s2 hpc2
  simp only [heq, ↓reduceIte] at hgs1 hpc3; subst hgs1
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans ((hr2 .x29 (by decide)).trans h1_29)
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans ((hr2 .x30 (by decide)).trans h1_30)
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  obtain ⟨s4, hc3, hpc4, hm3, hr4_21, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3909) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p2.head s3 hpc3 h3_29 ctx.acc
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 u := hr4_21.trans ((congrFun hm03 _).trans huSlot)
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  have h4_ne0 : s4.getReg .x21 ≠ s4.getReg .x0 := by
    rw [h4_21, getReg_x0]; intro h
    have hv := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.beta_le_256; omega)] at hv; omega
  obtain ⟨s5, gs2, hc4, hgs2, hpc5, hm4, hr5⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_BACKTRACK; omega) .x21 .x0 p3 s4 hpc4
  rw [ite_eq_left h4_ne0] at hgs2 hpc5; subst hgs2
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 u := (hr5 .x21).trans h4_21
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30).trans h4_30
  have hm05 : s5.mem = s0.mem := hm4.trans (hm3.trans hm03)
  -- `bkzZ[u] := 0`
  obtain ⟨s6, hc5, hpc6, hm5, hr6_20, hr6⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 3912) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzZ) (by have := ctx.sLe; have := ctx.beta_le_256; omega) p4 s5 hpc5 h5_29 h5_21
  have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 u := (hr6 .x21 (by decide) (by decide)).trans h5_21
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide) (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide) (by decide)).trans h5_30
  have hZu_p : (BkzWord.mk .bkzZ u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨s7, hc6, hpc7, hreal7, hcf7, hr7⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 3920) (by omega)
    .x20 .x0 p5.head s6 hpc6 ((hreal.of_mem_eq hm05).of_mem_eq hm5) ctx.acc ⟨.bkzZ, u⟩ hZu_p hr6_20
  have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 u := (hr7 .x21).trans h6_21
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30).trans h6_30
  -- `bkzMode[u] := 0`
  obtain ⟨s8, hc7, hpc8, hm7, hr8_20, hr8⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 3921) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzMode.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzMode) (by have := ctx.sLe; have := ctx.beta_le_256; omega) p6 s7 hpc7 h7_29 h7_21
  have h8_21 : s8.getReg .x21 = BitVec.ofNat 64 u := (hr8 .x21 (by decide) (by decide)).trans h7_21
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide) (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide) (by decide)).trans h7_30
  have hMu_p : (BkzWord.mk .bkzMode u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨s9, hc8, hpc9, hreal9, hcf9, hr9⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 3929) (by omega)
    .x20 .x0 p7.head s8 hpc8 (hreal7.of_mem_eq hm7) ctx.acc ⟨.bkzMode, u⟩ hMu_p hr8_20
  have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 u := (hr9 .x21).trans h8_21
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hr9 .x29).trans h8_29
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 := (hr9 .x30).trans h8_30
  -- `bkzPartial[u] := 0`
  obtain ⟨s10, hc9, hpc10, hm9, hr10_20, hr10⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3930) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg)
    (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzPartial) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzPartial) p8 s9 hpc9 h9_29 h9_21
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide) (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide) (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_10, hr11⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3943) (by omega)
    .x10 .x0 (by decide) 0 p9.head s10 hpc10
  have h11_10 : s11.getReg .x10 = BitVec.ofNat 64 0 := by rw [hr11_10, getReg_x0]; decide
  have h11_20 : s11.getReg .x20 = (AnyCell.bkz ⟨.bkzPartial, u⟩).pointer cfg heap := (hr11 .x20 (by decide)).trans hr10_20
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  have hPu_p : (AnyCell.bkz ⟨.bkzPartial, u⟩).placed cfg := by change u < cfg.beta + 1; have := ctx.sLe; omega
  obtain ⟨s12, hset, _⟩ := call_set_small_live (cfg := cfg) (regions := regions) (caller := 3944) (by omega)
    p9.tail.head s11 hpc11 ((hreal9.of_mem_eq hm9).of_mem_eq hm10) ctx.acc (.bkz ⟨.bkzPartial, u⟩) hPu_p h11_20 (by rw [h11_10]; exact digit_zero)
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hset.registers .x29 (Or.inl rfl)).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hset.registers .x30 (Or.inr rfl)).trans h11_30
  have hcf_0_12 : ControlFrame s0 s12 heap :=
    ((((CellControl64.of_memory (hm5.trans hm05)).trans hcf7).trans (CellControl64.of_memory hm7)).trans hcf9).trans
      (((CellControl64.of_memory hm9).trans (CellControl64.of_memory hm10)).trans hset.controls)
  -- `SLOT_U := u - 1; JAL IDX_ENUM_ENTER`
  obtain ⟨s13, hc12, hpc13, hm12, hr13_21, hr13⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3945) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p9.tail.tail.head s12 hset.pc h12_29 ctx.acc
  have h13_21 : s13.getReg .x21 = BitVec.ofNat 64 u := hr13_21.trans ((hcf_0_12 SLOT_U (by unfold SLOT_U; omega)).trans huSlot)
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide)).trans h12_29
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 := (hr13 .x30 (by decide)).trans h12_30
  obtain ⟨s14, hc13, hpc14, hm13, hr14_21, hr14⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3946) (by omega)
    .x21 .x21 (by decide) (-1) p9.tail.tail.tail.head s13 hpc13
  have h14_21 : s14.getReg .x21 = BitVec.ofNat 64 (u - 1) := by
    rw [hr14_21, h13_21]; exact bv_sub_one hu0 (by have := ctx.sLe; have := ctx.beta_le_256; omega)
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29 (by decide)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hr14 .x30 (by decide)).trans h13_30
  obtain ⟨s15, hc14, hpc15, hreal15, h15_u, h15_slots, hr15⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3947) (by omega)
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
  simpa only [h11_10, getReg_x0, BitVec.toNat_zero, Nat.cast_zero] using hreal_fin

/-! ### Block 7: `blk07_enumEnterZigzag` (`3949..4093`) -/

def blk07BodyBoundAt (L : Nat) : Nat :=
  76 * L + 400

def blk07CyclesBoundAt (cfg : BkzConfig) (L : Nat) : Nat :=
  cfg.beta * (blk07BodyBoundAt L + 7) + 40

private theorem blk07_cuBody_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u r : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hβ72 : cfg.beta ≤ 72)
    (hur : u < r) (hrs : r < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (z : Fin (stop - pos) → Int)
    (hz : TailCoordGeom (stop - pos) z u)
    (hnat : HasNativeBase cells sState)
    (hLiveCu : live ⟨.bkzC, u⟩)
    (hCu : cells (.bkz ⟨.bkzC, u⟩) = partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ r)
    (hZr : words ⟨.bkzZ, r⟩ = BitVec.ofInt 64 (z ⟨r, hrs⟩))
    (pB0 : CodeSlice (bkzImage cfg) 3982 [.LD .x21 .x29 (immediate SLOT_R)])
    (pB1 : CodeSlice (bkzImage cfg) 3983 (loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg)))
    (pB2 : CodeSlice (bkzImage cfg) 3991 [.LD .x22 .x20 0])
    (pB3 : CodeSlice (bkzImage cfg) 3992 (gateNe .x22 .x0 3992 IDX_COMPUTE_CU_TAIL))
    (pB4 : CodeSlice (bkzImage cfg) 3994 (int64ToSmall cfg .x22 0 3994))
    (pB5 : CodeSlice (bkzImage cfg) 4008 (loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0))
    (pB6 : CodeSlice (bkzImage cfg) 4014 [.LD .x21 .x29 (immediate SLOT_POS), .LD .x22 .x29 (immediate SLOT_R),
      .ADD .x22 .x21 .x22, .LD .x23 .x29 (immediate SLOT_U), .ADD .x23 .x21 .x23])
    (pB7 : CodeSlice (bkzImage cfg) 4019 (matrixIdx .x21 .x22 .x23))
    (pB8 : CodeSlice (bkzImage cfg) 4021 (loadCellPtrReg .x19 .x21 Kind.nu.base Kind.nu.stride))
    (pB9 : CodeSlice (bkzImage cfg) 4034 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0))
    (pB10 : CodeSlice (bkzImage cfg) 4040 [.JAL .x1 (jalOff 4040 LEAF_MUL), .LD .x21 .x29 (immediate SLOT_U)])
    (pB11 : CodeSlice (bkzImage cfg) 4042 (loadCellPtrReg .x18 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)))
    (pB12 : CodeSlice (bkzImage cfg) 4055 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0))
    (pB13 : CodeSlice (bkzImage cfg) 4061 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1))
    (pB14 : CodeSlice (bkzImage cfg) 4067 [.JAL .x1 (jalOff 4067 LEAF_ADD)])
    (pB15 : CodeSlice (bkzImage cfg) 4068 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1))
    (pB16 : CodeSlice (bkzImage cfg) 4074 [.LD .x21 .x29 (immediate SLOT_U)])
    (pB17 : CodeSlice (bkzImage cfg) 4075 (loadCellPtrReg .x20 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)))
    (pB18 : CodeSlice (bkzImage cfg) 4088 [.JAL .x1 (jalOff 4088 LEAF_COPY)])
    (sB : State) (hpc : sB.pc = pcAt 3982)
    (h29 : sB.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : sB.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hU : sB.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hR : sB.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r)
    (hreal : RealizesLive cfg sB heap live cells words) :
    ∃ t bs bc live' cells' words',
      Cps (bkzImage cfg) regions sB t bs bc ∧
      bs ≤ blk07BodyBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) ∧
      bc ≤ blk07BodyBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) ∧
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
  have _hβ256 := ctx.beta_le_256
  have hm256 := ctx.maxDim_le_256
  set L := detLimbAt cfg.maxDim (pos + u + 1)
  have hL_pos : 0 < L := detLimbAt_pos cfg.maxDim (pos + u + 1)
  have hL_le_bound : L ≤ detLimbBound cfg :=
    detLimbAt_le_bound hm256 (by have := ctx.stopLe; have := ctx.kLe; omega)
  have hL_le : L ≤ 1345 := hL_le_bound.trans (detLimbBound_le_1345 hm256)
  have hcapC := capC_ge hm256
  obtain ⟨s0, hc0, hpc0, hm0, hr0_21, hr0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3982) (by omega)
    .x21 (by decide) (by unfold SLOT_R; omega) pB0.head sB hpc h29 ctx.acc
  have h0_21 : s0.getReg .x21 = BitVec.ofNat 64 r := hr0_21.trans hR
  have h0_29 : s0.getReg .x29 = BitVec.ofNat 64 heap := (hr0 .x29 (by decide)).trans h29
  have h0_30 : s0.getReg .x30 = sB.getReg .x30 := hr0 .x30 (by decide)
  obtain ⟨s1, hc1, hpc1, hm1, hr1_20, hr1⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 3983) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzZ) (by have := ctx.sLe; have := ctx.beta_le_256; omega) pB1 s0 hpc0 h0_29 h0_21
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide) (by decide)).trans h0_29
  have h1_30 : s1.getReg .x30 = sB.getReg .x30 := (hr1 .x30 (by decide) (by decide)).trans h0_30
  have hZr_p : (BkzWord.mk .bkzZ r).placed cfg := by change r < cfg.beta; have := ctx.sLe; omega
  obtain ⟨s2, hc2, hpc2, hm2, hr2_22, hr2⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 3991) (by omega)
    .x22 .x20 (by decide) pB2.head s1 hpc1 ((hreal.of_mem_eq hm0).of_mem_eq hm1) ctx.acc ⟨.bkzZ, r⟩ hZr_p hr1_20
  have h2_22 : s2.getReg .x22 = BitVec.ofInt 64 (z ⟨r, hrs⟩) := hr2_22.trans hZr
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = sB.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  have hm_B2 : s2.mem = sB.mem := hm2.trans (hm1.trans hm0)
  have hz_lt57 : |z ⟨r, hrs⟩| < (2 : Int) ^ 57 := tailCoordGeom_lt_two_pow_57 (le_trans ctx.sLe hβ72) hz ⟨r, hrs⟩ hur
  have hz_small : |z ⟨r, hrs⟩| < (2 : Int) ^ 60 := lt_trans hz_lt57 (by norm_num)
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
      by unfold blk07BodyBoundAt; omega, by unfold blk07BodyBoundAt; omega, hpc3,
      hreal.of_mem_eq hm_B3, fun _ h => h, BaseNonWideEq.refl cells, hCu.trans hpt.symm,
      fun _ _ _ => rfl, fun _ _ => rfl, CellControl64.of_memory hm_B3, h3_29, h3_30⟩
  · have hne0 : s2.getReg .x22 ≠ s2.getReg .x0 := by
      rw [h2_22, getReg_x0]
      exact mt (bv_ofInt_eq_zero_iff hz_small).mp hz0
    rw [ite_eq_left hne0] at hgs hpc3; subst hgs
    have h3_22 : s3.getReg .x22 = BitVec.ofInt 64 (z ⟨r, hrs⟩) := (hr3 .x22).trans h2_22
    -- `int64ToSmall cfg .x22 0 3994`
    have hSm0_p : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
    obtain ⟨s4, hc4, hpc4, hreal4, hcf4, h4_29', h4_30'⟩ := int64ToSmall_live (cfg := cfg) (regions := regions)
      (smallIdx := 0) (cur := 3994) (by omega) .x22 (by decide) (by omega)
      (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzScalarTmp) (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzSmall, 0⟩ hSm0_p)
      pB4 s3 hpc3 h3_29 (hreal.of_mem_eq hm_B3) ctx.acc
    have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := h4_29'.trans h3_29
    have h4_30 : s4.getReg .x30 = sB.getReg .x30 := h4_30'.trans h3_30
    let live1 := addLive live (.bkz ⟨.bkzSmall, 0⟩)
    let cells1 := updateMap cells (.bkz ⟨.bkzSmall, 0⟩) (z ⟨r, hrs⟩)
    let words1 := updateMap words ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (z ⟨r, hrs⟩))
    have hreal4' : RealizesLive cfg s4 heap live1 cells1 words1 := by
      have ht : (s3.getReg .x22).toInt = z ⟨r, hrs⟩ := by rw [h3_22]; exact bv_ofInt_toInt_small hz_small
      rw [ht, h3_22] at hreal4; exact hreal4
    have hcf_B4 : ControlFrame sB s4 heap := (CellControl64.of_memory hm_B3).trans hcf4
    -- `wide[0] := bkzSmall[0] * nu[pos+r, pos+u]`
    obtain ⟨s5, hc5, hpc5, hm5, hr5_18, hr5⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4008) (by omega)
      .x18 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
      (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzSmall, 0⟩ hSm0_p) pB5 s4 hpc4 h4_29
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
    have h5_30 : s5.getReg .x30 = sB.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
    obtain ⟨s6, hc6, hpc6, hm6, hr6_21, hr6⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4014) (by omega)
      .x21 (by decide) (by unfold SLOT_POS; omega) pB6.head s5 hpc5 h5_29 ctx.acc
    have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 pos := hr6_21.trans ((congrFun hm5 _).trans ((hcf_B4 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos))
    have h6_18 : s6.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr6 .x18 (by decide)).trans hr5_18
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
    have h6_30 : s6.getReg .x30 = sB.getReg .x30 := (hr6 .x30 (by decide)).trans h5_30
    obtain ⟨s7, hc7, hpc7, hm7, hr7_22, hr7⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4015) (by omega)
      .x22 (by decide) (by unfold SLOT_R; omega) pB6.tail.head s6 hpc6 h6_29 ctx.acc
    have h7_22 : s7.getReg .x22 = BitVec.ofNat 64 r := hr7_22.trans ((congrFun (hm6.trans hm5) _).trans ((hcf_B4 SLOT_R (by unfold SLOT_R; omega)).trans hR))
    have h7_18 : s7.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr7 .x18 (by decide)).trans h6_18
    have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 pos := (hr7 .x21 (by decide)).trans h6_21
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
    have h7_30 : s7.getReg .x30 = sB.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
    obtain ⟨s8, hc8, hpc8, hm8, hr8_22, hr8⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4016) (by omega)
      .x22 .x21 .x22 (by decide) pB6.tail.tail.head s7 hpc7
    have h8_22 : s8.getReg .x22 = BitVec.ofNat 64 (pos + r) := by rw [hr8_22, h7_21, h7_22]; exact bv_add_nat
    have h8_18 : s8.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr8 .x18 (by decide)).trans h7_18
    have h8_21 : s8.getReg .x21 = BitVec.ofNat 64 pos := (hr8 .x21 (by decide)).trans h7_21
    have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
    have h8_30 : s8.getReg .x30 = sB.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
    obtain ⟨s9, hc9, hpc9, hm9, hr9_23, hr9⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4017) (by omega)
      .x23 (by decide) (by unfold SLOT_U; omega) pB6.tail.tail.tail.head s8 hpc8 h8_29 ctx.acc
    have hm48 : s8.mem = s4.mem := hm8.trans (hm7.trans (hm6.trans hm5))
    have h9_23 : s9.getReg .x23 = BitVec.ofNat 64 u := hr9_23.trans ((congrFun hm48 _).trans ((hcf_B4 SLOT_U (by unfold SLOT_U; omega)).trans hU))
    have h9_18 : s9.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr9 .x18 (by decide)).trans h8_18
    have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 pos := (hr9 .x21 (by decide)).trans h8_21
    have h9_22 : s9.getReg .x22 = BitVec.ofNat 64 (pos + r) := (hr9 .x22 (by decide)).trans h8_22
    have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hr9 .x29 (by decide)).trans h8_29
    have h9_30 : s9.getReg .x30 = sB.getReg .x30 := (hr9 .x30 (by decide)).trans h8_30
    obtain ⟨s10, hc10, hpc10, hm10, hr10_23, hr10⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4018) (by omega)
      .x23 .x21 .x23 (by decide) pB6.tail.tail.tail.tail.head s9 hpc9
    have h10_23 : s10.getReg .x23 = BitVec.ofNat 64 (pos + u) := by rw [hr10_23, h9_21, h9_23]; exact bv_add_nat
    have h10_18 : s10.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr10 .x18 (by decide)).trans h9_18
    have h10_22 : s10.getReg .x22 = BitVec.ofNat 64 (pos + r) := (hr10 .x22 (by decide)).trans h9_22
    have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
    have h10_30 : s10.getReg .x30 = sB.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
    obtain ⟨s11, hc11, hpc11, hm11, hr11_21, hr11⟩ := ex_matrixIdx (whole := bkzImage cfg) (regions := regions) (start := 4019) (by omega)
      .x21 .x22 .x23 (by decide) (by decide) (by have := ctx.stopLe; have := ctx.kLe; omega)
      pB7 s10 hpc10 h10_22 h10_23
    have h11_18 : s11.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr11 .x18 (by decide)).trans h10_18
    have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
    have h11_30 : s11.getReg .x30 = sB.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
    obtain ⟨s12, hc12, hpc12, hm12, hr12_19, hr12⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4021) (by omega)
      .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
      Kind.nu.base Kind.nu.stride (baseKind_base_add_16_lt .nu) (baseKind_stride_lt .nu) pB8 s11 hpc11 h11_29 hr11_21
    have h12_18 : s12.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr12 .x18 (by decide) (by decide)).trans h11_18
    have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide) (by decide)).trans h11_29
    have h12_30 : s12.getReg .x30 = sB.getReg .x30 := (hr12 .x30 (by decide) (by decide)).trans h11_30
    obtain ⟨s13, hc13, hpc13, hm13, hr13_20, hr13⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4034) (by omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) pB9 s12 hpc12 h12_29
    have h13_18 : s13.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr13 .x18 (by decide)).trans h12_18
    have h13_19 : s13.getReg .x19 = (AnyCell.base ⟨.nu, 256 * (pos + r) + (pos + u)⟩).pointer cfg heap := (hr13 .x19 (by decide)).trans hr12_19
    have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide)).trans h12_29
    have h13_30 : s13.getReg .x30 = sB.getReg .x30 := (hr13 .x30 (by decide)).trans h12_30
    have hm4_13 : s13.mem = s4.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm48))))
    have hreal13 := hreal4'.of_mem_eq hm4_13
    have hNu_p : (AnyCell.base ⟨.nu, 256 * (pos + r) + (pos + u)⟩).placed cfg := by
      change 256 * (pos + r) + (pos + u) < 65536; have := ctx.stopLe; have := ctx.kLe; omega
    have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
    have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
    have hCu_p : (AnyCell.bkz ⟨.bkzC, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
    let m1 := Digit32Cell.usedLength s13 ((AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap)
    let n1 := Digit32Cell.usedLength s13 ((AnyCell.base ⟨.nu, 256 * (pos + r) + (pos + u)⟩).pointer cfg heap)
    have hm1_le : m1 ≤ 2 := (hreal13.cellValid (.bkz ⟨.bkzSmall, 0⟩) hSm0_p (Or.inr rfl)).1.fits
    have hnat1 : HasNativeBase cells1 sState := hnat.of_nonWideEq BaseNonWideEq.update_bkz
    have hn1_le : n1 ≤ L := by
      apply hreal13.usedLength_le hNu_p trivial hL_pos
      rw [hnat1.nu_eq (pos + r) (pos + u) (by have := ctx.stopLe; omega) (by omega)]
      exact nu_natAbs_lt_limbAt hm256 ctx.kLe ctx.boundary ctx.detPow ctx.reduced ⟨pos + r, by have := ctx.stopLe; omega⟩ ⟨pos + u, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
    obtain ⟨s14, ms1, mc1, hmul, hms1_le, hmc1_le⟩ := call_mul_live (cfg := cfg) (regions := regions)
      (caller := 4040) (by omega) pB10.head s13 hpc13 hreal13 ctx.acc
      (.bkz ⟨.bkzSmall, 0⟩) (.base ⟨.nu, 256 * (pos + r) + (pos + u)⟩) (.base ⟨.wide, 0⟩)
      hSm0_p (Or.inr rfl) hNu_p trivial hW0_p (by intro h; cases h) (by intro h; cases h) h13_18 h13_19 hr13_20 m1 n1 rfl rfl (by change m1 + n1 ≤ 172720; omega)
    have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hmul.registers .x29 (Or.inl rfl)).trans h13_29
    have h14_30 : s14.getReg .x30 = sB.getReg .x30 := (hmul.registers .x30 (Or.inr rfl)).trans h13_30
    let term := blockNu sState pos stop ctx.stopLe ⟨r, hrs⟩ ⟨u, by omega⟩ * z ⟨r, hrs⟩
    let cells2 := updateMap cells1 (.base ⟨.wide, 0⟩) term
    have hreal14 : RealizesLive cfg s14 heap live1 cells2 words1 := by
      have heq : cells1 (.bkz ⟨.bkzSmall, 0⟩) * cells1 (.base ⟨.nu, 256 * (pos + r) + (pos + u)⟩) = term := by
        simp only [cells1, updateMap, ↓reduceIte, reduceCtorEq]
        rw [hnat.nu_eq (pos + r) (pos + u) (by have := ctx.stopLe; omega) (by omega)]; unfold term blockNu; ring
      simpa only [cells2, heq, addLive] using hmul.realizes
    have hcf_B14 : ControlFrame sB s14 heap := (hcf_B4.trans (CellControl64.of_memory hm4_13)).trans hmul.controls
    -- `wide[1] := bkzC[u] + wide[0]`
    obtain ⟨s15, hc15, hpc15, hm15, hr15_21, hr15⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4041) (by omega)
      .x21 (by decide) (by unfold SLOT_U; omega) pB10.tail.head s14 hmul.pc h14_29 ctx.acc
    have h15_21 : s15.getReg .x21 = BitVec.ofNat 64 u := hr15_21.trans ((hcf_B14 SLOT_U (by unfold SLOT_U; omega)).trans hU)
    have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (hr15 .x29 (by decide)).trans h14_29
    have h15_30 : s15.getReg .x30 = sB.getReg .x30 := (hr15 .x30 (by decide)).trans h14_30
    obtain ⟨s16, hc16, hpc16, hm16, hr16_18, hr16⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4042) (by omega)
      .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
      (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
      (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzC) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzC) pB11 s15 hpc15 h15_29 h15_21
    have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide) (by decide)).trans h15_29
    have h16_30 : s16.getReg .x30 = sB.getReg .x30 := (hr16 .x30 (by decide) (by decide)).trans h15_30
    obtain ⟨s17, hc17, hpc17, hm17, hr17_19, hr17⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4055) (by omega)
      .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) pB12 s16 hpc16 h16_29
    have h17_18 : s17.getReg .x18 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr17 .x18 (by decide)).trans hr16_18
    have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 heap := (hr17 .x29 (by decide)).trans h16_29
    have h17_30 : s17.getReg .x30 = sB.getReg .x30 := (hr17 .x30 (by decide)).trans h16_30
    obtain ⟨s18, hc18, hpc18, hm18, hr18_20, hr18⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4061) (by omega)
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
      exact partialTailSum_natAbs_lt ctx hβ72 z ⟨u, by omega⟩ r hz
    have hn2_le : n2 ≤ L + 2 := by
      apply hreal18.usedLength_le hW0_p trivial (by omega)
      simp only [cells2, updateMap, ↓reduceIte, term, Int.natAbs_mul]
      have h1 := nu_natAbs_lt_limbAt hm256 ctx.kLe ctx.boundary ctx.detPow ctx.reduced ⟨pos + r, by have := ctx.stopLe; omega⟩ ⟨pos + u, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
      have h2 : (z ⟨r, hrs⟩).natAbs < 2 ^ 64 := by
        have h := hz_lt57; rw [Int.abs_eq_natAbs] at h
        have : (z ⟨r, hrs⟩).natAbs < 2 ^ 57 := by exact_mod_cast h
        omega
      calc (blockNu sState pos stop ctx.stopLe ⟨r, hrs⟩ ⟨u, by omega⟩).natAbs * (z ⟨r, hrs⟩).natAbs
          < 2 ^ (32 * L) * 2 ^ 64 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (32 * (L + 2)) := by rw [← Nat.pow_add, show 32 * L + 64 = 32 * (L + 2) by ring]
    obtain ⟨s19, cAdd, hadd, hcAdd_le⟩ := call_add_sub_live (cfg := cfg) (regions := regions)
      false (caller := 4067) (by omega) pB14.head s18 hpc18 hreal18 ctx.acc
      (.bkz ⟨.bkzC, u⟩) (.base ⟨.wide, 0⟩) (.base ⟨.wide, 1⟩)
      hCu_p (Or.inl hLiveCu) hW0_p trivial hW1_p (by intro h; cases h) (by intro h; cases h) h18_18 h18_19 hr18_20 m2 n2 rfl rfl (by change max m2 n2 + 1 ≤ 172720; omega)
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
    obtain ⟨s20, hc20, hpc20, hm20, hr20_18, hr20⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4068) (by omega)
      .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) pB15 s19 hadd.pc h19_29
    have h20_29 : s20.getReg .x29 = BitVec.ofNat 64 heap := (hr20 .x29 (by decide)).trans h19_29
    have h20_30 : s20.getReg .x30 = sB.getReg .x30 := (hr20 .x30 (by decide)).trans h19_30
    obtain ⟨s21, hc21, hpc21, hm21, hr21_21, hr21⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4074) (by omega)
      .x21 (by decide) (by unfold SLOT_U; omega) pB16.head s20 hpc20 h20_29 ctx.acc
    have h21_21 : s21.getReg .x21 = BitVec.ofNat 64 u := hr21_21.trans ((congrFun hm20 _).trans ((hcf_B19 SLOT_U (by unfold SLOT_U; omega)).trans hU))
    have h21_18 : s21.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr21 .x18 (by decide)).trans hr20_18
    have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 heap := (hr21 .x29 (by decide)).trans h20_29
    have h21_30 : s21.getReg .x30 = sB.getReg .x30 := (hr21 .x30 (by decide)).trans h20_30
    obtain ⟨s22, hc22, hpc22, hm22, hr22_20, hr22⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4075) (by omega)
      .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
      (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
      (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzC) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzC) pB17 s21 hpc21 h21_29 h21_21
    have h22_18 : s22.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr22 .x18 (by decide) (by decide)).trans h21_18
    have h22_29 : s22.getReg .x29 = BitVec.ofNat 64 heap := (hr22 .x29 (by decide) (by decide)).trans h21_29
    have h22_30 : s22.getReg .x30 = sB.getReg .x30 := (hr22 .x30 (by decide) (by decide)).trans h21_30
    have hm19_22 : s22.mem = s19.mem := hm22.trans (hm21.trans hm20)
    have hreal22 := hreal19.of_mem_eq hm19_22
    let cLen := Digit32Cell.usedLength s22 ((AnyCell.base ⟨.wide, 1⟩).pointer cfg heap)
    have hcLen_le : cLen ≤ L + 2 := by
      apply hreal22.usedLength_le hW1_p trivial (by omega)
      simp only [cells3, updateMap, ↓reduceIte]
      exact partialTailSum_natAbs_lt ctx hβ72 z ⟨u, by omega⟩ (r + 1) hz
    obtain ⟨s23, hcopy, _⟩ := call_copy_live (cfg := cfg) (regions := regions)
      (caller := 4088) (by omega) pB18.head s22 hpc22 hreal22 ctx.acc
      (.base ⟨.wide, 1⟩) (.bkz ⟨.bkzC, u⟩) hW1_p trivial hCu_p (by intro h; cases h) h22_18 hr22_20 cLen rfl (by change cLen ≤ cfg.capC; omega)
    let cells4 := updateMap cells3 (.bkz ⟨.bkzC, u⟩) (partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ (r + 1))
    have hcps_all := ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans
      ((((((hc5.trans hc6).trans hc7).trans hc8).trans (hc9.trans hc10)).trans ((hc11.trans hc12).trans hc13)).trans hmul.execution)).trans
      ((((hc15.trans hc16).trans hc17).trans hc18).trans hadd.execution)).trans (((hc20.trans hc21).trans hc22).trans hcopy.execution)
    have hmul_b : 14 * m1 * n1 ≤ 28 * L := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm1_le) hn1_le; omega
    refine ⟨s23, _, _, addLive live1 (.bkz ⟨.bkzC, u⟩), cells4, words1, hcps_all,
      by unfold blk07BodyBoundAt; omega, by unfold blk07BodyBoundAt; omega, hcopy.pc,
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
    (hβ72 : cfg.beta ≤ 72)
    (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (z : Fin (stop - pos) → Int)
    (hz : TailCoordGeom (stop - pos) z u)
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
      bs ≤ blk07CyclesBoundAt cfg (detLimbAt cfg.maxDim (pos + u + 1)) ∧
      bc ≤ blk07CyclesBoundAt cfg (detLimbAt cfg.maxDim (pos + u + 1)) ∧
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
  have _hβ256 := ctx.beta_le_256
  have hbs := ctx.heap_base_space
  let s := stop - pos
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3950) (by unfold IDX_ENUM_ENTER_ZIGZAG; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3958) (by rw [len_loadWordAddrReg])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3960) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 3973) (by rw [len_loadCellPtrReg])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 3978) rfl
  have ⟨pHead, hslices⟩ := hslices.seq_cons_eq (next := 3982) (by rw [len_loopHead])
  have ⟨pB0, hslices⟩ := hslices.seq_cons_eq (next := 3983) rfl
  have ⟨pB1, hslices⟩ := hslices.seq_cons_eq (next := 3991) (by rw [len_loadWordAddrReg])
  have ⟨pB2, hslices⟩ := hslices.seq_cons_eq (next := 3992) rfl
  have ⟨pB3, hslices⟩ := hslices.seq_cons_eq (next := 3994) (by rw [len_gateNe])
  have ⟨pB4, hslices⟩ := hslices.seq_cons_eq (next := 4008) (by rw [len_int64ToSmall])
  have ⟨pB5, hslices⟩ := hslices.seq_cons_eq (next := 4014) (by rw [len_loadCellPtrConst])
  have ⟨pB6, hslices⟩ := hslices.seq_cons_eq (next := 4019) rfl
  have ⟨pB7, hslices⟩ := hslices.seq_cons_eq (next := 4021) (by rw [len_matrixIdx])
  have ⟨pB8, hslices⟩ := hslices.seq_cons_eq (next := 4034) (by rw [len_loadCellPtrReg])
  have ⟨pB9, hslices⟩ := hslices.seq_cons_eq (next := 4040) (by rw [len_loadCellPtrConst])
  have ⟨pB10, hslices⟩ := hslices.seq_cons_eq (next := 4042) rfl
  have ⟨pB11, hslices⟩ := hslices.seq_cons_eq (next := 4055) (by rw [len_loadCellPtrReg])
  have ⟨pB12, hslices⟩ := hslices.seq_cons_eq (next := 4061) (by rw [len_loadCellPtrConst])
  have ⟨pB13, hslices⟩ := hslices.seq_cons_eq (next := 4067) (by rw [len_loadCellPtrConst])
  have ⟨pB14, hslices⟩ := hslices.seq_cons_eq (next := 4068) rfl
  have ⟨pB15, hslices⟩ := hslices.seq_cons_eq (next := 4074) (by rw [len_loadCellPtrConst])
  have ⟨pB16, hslices⟩ := hslices.seq_cons_eq (next := 4075) rfl
  have ⟨pB17, hslices⟩ := hslices.seq_cons_eq (next := 4088) (by rw [len_loadCellPtrReg])
  have ⟨pB18, hslices⟩ := hslices.seq_cons_eq (next := 4089) rfl
  have ⟨pTail, _⟩ := hslices.seq_cons_eq (next := 4093) (by rw [len_loopTail])
  -- Setup (`3949..3978`): `bkzMode[u] := 1`, `bkzC[u] := 0`, `SLOT_R := u + 1`
  obtain ⟨sa0, hc0, hpc0, hm0, hr0_21, hr0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3949) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h0_21 : sa0.getReg .x21 = BitVec.ofNat 64 u := hr0_21.trans hU
  have h0_29 : sa0.getReg .x29 = BitVec.ofNat 64 heap := (hr0 .x29 (by decide)).trans h29
  have h0_30 : sa0.getReg .x30 = s0.getReg .x30 := hr0 .x30 (by decide)
  obtain ⟨sa1, hc1, hpc1, hm1, hr1_20, hr1⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 3950) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzMode.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzMode) (by have := ctx.sLe; have := ctx.beta_le_256; omega) p1 sa0 hpc0 h0_29 h0_21
  have h1_21 : sa1.getReg .x21 = BitVec.ofNat 64 u := (hr1 .x21 (by decide) (by decide)).trans h0_21
  have h1_29 : sa1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide) (by decide)).trans h0_29
  have h1_30 : sa1.getReg .x30 = s0.getReg .x30 := (hr1 .x30 (by decide) (by decide)).trans h0_30
  obtain ⟨sa2, hc2, hpc2, hm2, hr2_22, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3958) (by omega)
    .x22 .x0 (by decide) 1 p2.head sa1 hpc1
  have h2_22 : sa2.getReg .x22 = BitVec.ofNat 64 1 := by rw [hr2_22, getReg_x0]; decide
  have h2_20 : sa2.getReg .x20 = (BkzWord.mk .bkzMode u).address cfg heap := (hr2 .x20 (by decide)).trans hr1_20
  have h2_21 : sa2.getReg .x21 = BitVec.ofNat 64 u := (hr2 .x21 (by decide)).trans h1_21
  have h2_29 : sa2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : sa2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  have hMu_p : (BkzWord.mk .bkzMode u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨sa3, hc3, hpc3, hreal3, hcf3, hr3⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 3959) (by omega)
    .x20 .x22 p2.tail.head sa2 hpc2 (((hreal.of_mem_eq hm0).of_mem_eq hm1).of_mem_eq hm2) ctx.acc ⟨.bkzMode, u⟩ hMu_p h2_20
  have h3_21 : sa3.getReg .x21 = BitVec.ofNat 64 u := (hr3 .x21).trans h2_21
  have h3_29 : sa3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : sa3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans h2_30
  obtain ⟨sa4, hc4, hpc4, hm4, hr4_20, hr4⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3960) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
    (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzC) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzC) p3 sa3 hpc3 h3_29 h3_21
  have h4_29 : sa4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide) (by decide)).trans h3_29
  have h4_30 : sa4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide) (by decide)).trans h3_30
  obtain ⟨sa5, hc5, hpc5, hm5, hr5_10, hr5⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3973) (by omega)
    .x10 .x0 (by decide) 0 p4.head sa4 hpc4
  have h5_10 : sa5.getReg .x10 = BitVec.ofNat 64 0 := by rw [hr5_10, getReg_x0]; decide
  have h5_20 : sa5.getReg .x20 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr5 .x20 (by decide)).trans hr4_20
  have h5_29 : sa5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : sa5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  have hCu_p : (AnyCell.bkz ⟨.bkzC, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨sa6, hset, _⟩ := call_set_small_live (cfg := cfg) (regions := regions) (caller := 3974) (by omega)
    p4.tail.head sa5 hpc5 ((hreal3.of_mem_eq hm4).of_mem_eq hm5) ctx.acc (.bkz ⟨.bkzC, u⟩) hCu_p h5_20 (by rw [h5_10]; exact digit_zero)
  have h6_29 : sa6.getReg .x29 = BitVec.ofNat 64 heap := (hset.registers .x29 (Or.inl rfl)).trans h5_29
  have h6_30 : sa6.getReg .x30 = s0.getReg .x30 := (hset.registers .x30 (Or.inr rfl)).trans h5_30
  have hcf_06 : ControlFrame s0 sa6 heap :=
    ((((CellControl64.of_memory (hm2.trans (hm1.trans hm0))).trans hcf3).trans
      (CellControl64.of_memory hm4)).trans (CellControl64.of_memory hm5)).trans hset.controls
  obtain ⟨sa7, hc7, hpc7, hm7, hr7_21, hr7⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3975) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p4.tail.tail.head sa6 hset.pc h6_29 ctx.acc
  have h7_21 : sa7.getReg .x21 = BitVec.ofNat 64 u := hr7_21.trans ((hcf_06 SLOT_U (by unfold SLOT_U; omega)).trans hU)
  have h7_29 : sa7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : sa7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨sa8, hc8, hpc8, hm8, hr8_21, hr8⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3976) (by omega)
    .x21 .x21 (by decide) 1 p4.tail.tail.tail.head sa7 hpc7
  have h8_21 : sa8.getReg .x21 = BitVec.ofNat 64 (u + 1) := by rw [hr8_21, h7_21]; exact bv_add_one
  have h8_29 : sa8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : sa8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  obtain ⟨sa9, hc9, hpc9, hreal9, h9_r, h9_slots, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3977) (by omega)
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
    refine ⟨by omega, addLive live (.bkz ⟨.bkzC, u⟩), updateMap cells (.bkz ⟨.bkzC, u⟩) 0,
      updateMap words ⟨.bkzMode, u⟩ (BitVec.ofNat 64 1), hpc9, (hr9 .x29).trans h8_29, (hr9 .x30).trans h8_30,
      h9_r.trans h8_21,
      (hsl_pre55 SLOT_S (by unfold SLOT_S; omega)).trans hS,
      (hsl_pre55 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos,
      (hsl_pre55 SLOT_U (by unfold SLOT_U; omega)).trans hU,
      htop_pre, by simpa only [h5_10, h2_22, BitVec.toNat_zero, Nat.cast_zero] using hreal9, fun _ h => Or.inl h, Or.inr rfl,
      BaseNonWideEq.update_bkz, by simp [updateMap, partialTailSum_base],
      fun bc h1 _ => by have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzC, u⟩ := fun heq => h1 (AnyCell.bkz.inj heq); simp [updateMap, h],
      by simp [updateMap], fun bw h1 _ => by simp [updateMap, h1], hsl_pre55⟩
  have hLoop := forLoop_at (cfg := cfg) (regions := regions)
    (heap := heap) (slotIdx := SLOT_R) (slotBound := SLOT_S)
    (headIdx := IDX_COMPUTE_CU_HEAD) (tailIdx := IDX_COMPUTE_CU_TAIL) (exitIdx := IDX_COMPUTE_CU_EXIT)
    (bound := s)
    (bodySteps := blk07BodyBoundAt (detLimbAt cfg.maxDim (pos + u + 1)))
    (bodyCycles := blk07BodyBoundAt (detLimbAt cfg.maxDim (pos + u + 1)))
    (by unfold IDX_COMPUTE_CU_HEAD; omega) (by unfold IDX_COMPUTE_CU_TAIL; omega) (by unfold IDX_COMPUTE_CU_EXIT; omega)
    (by unfold SLOT_R; omega) (by unfold SLOT_S; omega) (by have := ctx.sLe; have := ctx.beta_le_256; omega)
    pHead pTail ctx.acc Inv
    (fun r st _ ⟨_, _, _, _, hpc', h29', _, hR', hS', _, _, _, _, _, _, _, _, _, _, _, _⟩ => ⟨hpc', h29', hR', hS'⟩)
    (fun r st hr ⟨hur, live_r, cells_r, words_r, _, _, h30', hR', hS', hPos', hU', hTop',
        hreal_r, hlive_sub, hlive_Cu, hbnw_r, hCu_r, hoth_r, hMode_r, hWoth_r, hsl_r⟩
      sB hBpc hBmem hB29 hB30 _ _ => by
      have hZr : words_r ⟨.bkzZ, r⟩ = BitVec.ofInt 64 (z ⟨r, hr⟩) :=
        (hWoth_r ⟨.bkzZ, r⟩ (by intro h; cases h) (by intro h; cases h)).trans (hZ ⟨r, hr⟩ hur)
      obtain ⟨sT, bs, bc, live', cells', words', hcps_b, hbs_b, hbc_b, hpcT, hrealT,
        hlive_b, hbnw_b, hCu_b, hoth_b, hWoth_b, hcf_b, hT29, hT30⟩ :=
        blk07_cuBody_at ctx hβ72 hur hr z hz (hnat.of_nonWideEq hbnw_r) hlive_Cu hCu_r hZr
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
  have hmul_b : (s - (u + 1)) * (blk07BodyBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) + 7) ≤
      cfg.beta * (blk07BodyBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) + 7) :=
    Nat.mul_le_mul_right _ (by have := ctx.sLe; omega)
  refine ⟨sEnd, 34 + lS, 35 + lC, live_F, cells_F, words_F, hcps_pre.trans hcps_L,
    by unfold blk07CyclesBoundAt; omega, by unfold blk07CyclesBoundAt; omega, hsEnd_pc,
    hreal_F.of_mem_eq hsEnd_mem, hlive_F, hlive_CuF, hbnw_F,
    hCu_F.trans (partialTailSum_top sState pos stop ctx.stopLe z ⟨u, hus⟩),
    hoth_F, hMode_F, hWoth_F, hsl_F.trans (SlotsBelowEq.of_mem_eq hsEnd_mem),
    (congrFun hsEnd_mem _).trans hLETop,
    (hsEnd_29.trans hLE29).trans h29.symm, hsEnd_30.trans hLE30⟩

/-! ### Block 8: `blk08_enumCenter` (`4093..4312`) -/

def blk08CyclesBoundAt (L : Nat) : Nat :=
  30 * (L + 3) * (L + 3) + 300 * (L + 3) + 1200

theorem blk08_enumCenter_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (C : Int)
    (hC_bound : 2 * |C| ≤ (2 : Int) ^ 58 * blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩)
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
      bs ≤ blk08CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) ∧
      bc ≤ blk08CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) ∧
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
  have _hβ256 := ctx.beta_le_256
  have hm256 := ctx.maxDim_le_256
  set L := detLimbAt cfg.maxDim (pos + u + 1)
  have hL_pos : 0 < L := detLimbAt_pos cfg.maxDim (pos + u + 1)
  have hL_le : L ≤ 1345 :=
    (detLimbAt_le_bound hm256 (by have := ctx.stopLe; have := ctx.kLe; omega)).trans
      (detLimbBound_le_1345 hm256)
  let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
  have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe ⟨u, hus⟩
  have hD_lt_nat := det_natAbs_lt_limbAt hm256 ctx.kLe ctx.boundary ctx.detPow ⟨pos + u + 1, by have := ctx.stopLe; omega⟩
  have hD_lt : D < (2 : Int) ^ (32 * L) := by
    unfold D blockD1
    have hcast : (((sState.d.get ⟨pos + u + 1, by have := ctx.stopLe; omega⟩ : Int)).natAbs : Int) <
        ((2 ^ (32 * L) : Nat) : Int) := by exact_mod_cast hD_lt_nat
    rwa [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast
  have hC_lt_pow : |C| < (2 : Int) ^ 60 * D := by
    have h1 : (2 : Int) ^ 58 * D < (2 * (2 : Int) ^ 60) * D :=
      mul_lt_mul_of_pos_right (by norm_num) hD_pos
    omega
  have h2C_nat : (2 * C).natAbs < 2 ^ (32 * (L + 2)) := by
    have habs : |2 * C| < (2 : Int) ^ 64 * (2 : Int) ^ (32 * L) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)]
      have h1 : (2 : Int) ^ 58 < (2 : Int) ^ 64 := by norm_num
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
      have h1 : 1 + (2 : Int) ^ 58 < (2 : Int) ^ 64 := by norm_num
      have h2 := mul_lt_mul'' h1 hD_lt (by positivity) hD_pos.le
      have h3 : D + (2 : Int) ^ 58 * D = (1 + (2 : Int) ^ 58) * D := by ring
      omega
    rw [← pow_add, show 64 + 32 * L = 32 * (L + 2) by ring, Int.abs_eq_natAbs] at habs
    exact_mod_cast habs
  have h2D_nat : (2 * D).natAbs < 2 ^ (32 * (L + 1)) := by
    have habs : 2 * D < (2 : Int) ^ 32 * (2 : Int) ^ (32 * L) := by
      have h1 : (2 : Int) < (2 : Int) ^ 32 := by norm_num
      exact mul_lt_mul'' h1 hD_lt (by positivity) hD_pos.le
    rw [← pow_add, show 32 + 32 * L = 32 * (L + 1) by ring] at habs
    exact natAbs_lt_two_pow_of_pos_lt (by omega) habs
  have hslices := (bkzBlockSlices cfg).b08
  unfold blk08_enumCenter at hslices
  have hz0_abs : |z0_rv D C| < (2 : Int) ^ 58 := z0_rv_abs_le_pow58 hD_pos hC_bound
  have hz0_small : |z0_rv D C| < (2 : Int) ^ 60 := lt_trans hz0_abs (by norm_num)
  have hz0_nat : (z0_rv D C).natAbs < 2 ^ (32 * 2) := by
    rw [Int.abs_eq_natAbs] at hz0_abs
    have : (z0_rv D C).natAbs < 2 ^ 58 := by exact_mod_cast hz0_abs
    omega
  -- Unpack all 28 sequential slices of `blk08_enumCenter`
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4098) (by unfold IDX_ENUM_CENTER; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4111) (by rw [len_loadCellPtrReg])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4112) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4118) (by rw [len_loadCellPtrConst])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4120) rfl
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 4133) (by rw [len_loadCellPtrReg])
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 4139) (by rw [len_loadCellPtrConst])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 4145) (by rw [len_loadCellPtrConst])
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 4147) rfl
  have ⟨p9, hslices⟩ := hslices.seq_cons_eq (next := 4160) (by rw [len_loadCellPtrReg])
  have ⟨p10, hslices⟩ := hslices.seq_cons_eq (next := 4161) rfl
  have ⟨p11, hslices⟩ := hslices.seq_cons_eq (next := 4167) (by rw [len_loadCellPtrConst])
  have ⟨p12, hslices⟩ := hslices.seq_cons_eq (next := 4168) rfl
  have ⟨p13, hslices⟩ := hslices.seq_cons_eq (next := 4174) (by rw [len_loadCellPtrConst])
  have ⟨p14, hslices⟩ := hslices.seq_cons_eq (next := 4180) (by rw [len_loadCellPtrConst])
  have ⟨p15, hslices⟩ := hslices.seq_cons_eq (next := 4186) (by rw [len_loadCellPtrConst])
  have ⟨p16, hslices⟩ := hslices.seq_cons_eq (next := 4188) rfl
  have ⟨p17, hslices⟩ := hslices.seq_cons_eq (next := 4194) (by rw [len_loadCellPtrConst])
  have ⟨p18, hslices⟩ := hslices.seq_cons_eq (next := 4208) (by rw [len_cellX18ToInt64])
  have ⟨p19, hslices⟩ := hslices.seq_cons_eq (next := 4209) rfl
  have ⟨p20, hslices⟩ := hslices.seq_cons_eq (next := 4217) (by rw [len_loadWordAddrReg])
  have ⟨p21, hslices⟩ := hslices.seq_cons_eq (next := 4218) rfl
  have ⟨p22, hslices⟩ := hslices.seq_cons_eq (next := 4224) (by rw [len_loadWordAddrConst])
  have ⟨p23, hslices⟩ := hslices.seq_cons_eq (next := 4230) (by rw [len_loadCellPtrConst])
  have ⟨p24, hslices⟩ := hslices.seq_cons_eq (next := 4231) rfl
  have ⟨p25, hslices⟩ := hslices.seq_cons_eq (next := 4237) (by rw [len_loadCellPtrConst])
  have ⟨p26, hslices⟩ := hslices.seq_cons_eq (next := 4238) rfl
  have ⟨p27, hslices⟩ := hslices.seq_cons_eq (next := 4251) (by rw [len_loadCellPtrReg])
  have ⟨p28, hslices⟩ := hslices.seq_cons_eq (next := 4257) (by rw [len_loadCellPtrConst])
  have ⟨p29, hslices⟩ := hslices.seq_cons_eq (next := 4258) rfl
  have ⟨p30, hslices⟩ := hslices.seq_cons_eq (next := 4264) (by rw [len_loadCellPtrConst])
  have ⟨p31, hslices⟩ := hslices.seq_cons_eq (next := 4265) rfl
  have ⟨p32, hslices⟩ := hslices.seq_cons_eq (next := 4278) (by rw [len_loadCellPtrReg])
  have ⟨p33, hslices⟩ := hslices.seq_cons_eq (next := 4284) (by rw [len_loadCellPtrConst])
  have ⟨p34, hslices⟩ := hslices.seq_cons_eq (next := 4285) rfl
  have ⟨p35, hslices⟩ := hslices.seq_cons_eq (next := 4291) (by rw [len_loadCellPtrConst])
  have ⟨p36, hslices⟩ := hslices.seq_cons_eq (next := 4299) (by rw [len_isPositiveX20])
  have ⟨p37, hslices⟩ := hslices.seq_cons_eq (next := 4303) rfl
  have ⟨p38, hslices⟩ := hslices.seq_cons_eq (next := 4311) (by rw [len_loadWordAddrReg])
  have ⟨p39, _⟩ := hslices.seq_cons_eq (next := 4312) rfl
  -- Placed cell facts
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  have hW2_p : (AnyCell.base ⟨.wide, 2⟩).placed cfg := by change 2 < 4; omega
  have hW3_p : (AnyCell.base ⟨.wide, 3⟩).placed cfg := by change 3 < 4; omega
  have hD_p : (AnyCell.base ⟨.determinant, pos + u + 1⟩).placed cfg := by
    change pos + u + 1 < 257; have := ctx.stopLe; have := ctx.kLe; omega
  have hCu_p : (AnyCell.bkz ⟨.bkzC, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hSm0_p : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
  have hZu_p : (BkzWord.mk .bkzZ u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hSt_p : (BkzWord.mk .bkzStep u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hTmp_p : (BkzWord.mk .bkzScalarTmp 0).placed cfg := by change 0 < 2; omega
  -- Stage 1 (`4093..4119`): `SLOT_TMP0 := pos + u + 1`; `wide[0] := bkzC[u] + bkzC[u] = 2 * C`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4093) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 pos := hr1_21.trans hPos
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4094) (by omega)
    .x22 (by decide) (by unfold SLOT_U; omega) p0.tail.head s1 hpc1 h1_29 ctx.acc
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 u := hr2_22.trans ((congrFun hm0 _).trans hU)
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 pos := (hr2 .x21 (by decide)).trans h1_21
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hm2, hr3_21, hr3⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4095) (by omega)
    .x21 .x21 .x22 (by decide) p0.tail.tail.head s2 hpc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (pos + u) := by rw [hr3_21, h2_21, h2_22]; exact bv_add_nat
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 u := (hr3 .x22 (by decide)).trans h2_22
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_21, hr4⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4096) (by omega)
    .x21 .x21 (by decide) 1 p0.tail.tail.tail.head s3 hpc3
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := by rw [hr4_21, h3_21]; exact bv_add_one
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 u := (hr4 .x22 (by decide)).trans h3_22
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  have hm04 : s4.mem = s0.mem := hm3.trans (hm2.trans (hm1.trans hm0))
  obtain ⟨s5, hc4, hpc5, hreal5, h5_t0, h5_slots, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4097) (by omega)
    .x21 (by unfold SLOT_TMP0; omega) p0.tail.tail.tail.tail.head s4 hpc4 h4_29 (hreal.of_mem_eq hm04) ctx.acc
  have h5_t0' : s5.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 (pos + u + 1) := h5_t0.trans h4_21
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 u := (hr5 .x22).trans h4_22
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30).trans h4_30
  have hsl_05 : SlotsBelowEq heap 58 s0 s5 :=
    (SlotsBelowEq.of_mem_eq hm04).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TMP0; omega) h5_slots)
  obtain ⟨s6, hc5, hpc6, hm5, hr6_18, hr6⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4098) (by omega)
    .x18 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
    (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzC) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzC) p1 s5 hpc5 h5_29 h5_22
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide) (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide) (by decide)).trans h5_30
  obtain ⟨s7, hc6, hpc7, hm6, hr7_19, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4111) (by omega)
    .x19 .x18 (by decide) 0 p2.head s6 hpc6
  have h7_19 : s7.getReg .x19 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := by rw [hr7_19, hr6_18]; change _ + 0#64 = _; exact BitVec.add_zero _
  have h7_18 : s7.getReg .x18 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr7 .x18 (by decide)).trans hr6_18
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨s8, hc7, hpc8, hm7, hr8_20, hr8⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4112) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p3 s7 hpc7 h7_29
  have h8_18 : s8.getReg .x18 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr8 .x18 (by decide)).trans h7_18
  have h8_19 : s8.getReg .x19 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr8 .x19 (by decide)).trans h7_19
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  have hm58 : s8.mem = s5.mem := hm7.trans (hm6.trans hm5)
  have hreal8 := hreal5.of_mem_eq hm58
  let m1 := Digit32Cell.usedLength s8 ((AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap)
  have hm1_le : m1 ≤ L + 2 := hreal8.usedLength_le hCu_p hLiveCu (by omega) (by rw [hCu]; exact hC_nat)
  obtain ⟨s9, cA1, hadd1, hcA1⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4118) (by omega)
    p4.head s8 hpc8 hreal8 ctx.acc (.bkz ⟨.bkzC, u⟩) (.bkz ⟨.bkzC, u⟩) (.base ⟨.wide, 0⟩)
    hCu_p hLiveCu hCu_p hLiveCu hW0_p (by intro h; cases h) (by intro h; cases h) h8_18 h8_19 hr8_20 m1 m1 rfl rfl (by change max m1 m1 + 1 ≤ 172720; omega)
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hadd1.registers .x29 (Or.inl rfl)).trans h8_29
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 := (hadd1.registers .x30 (Or.inr rfl)).trans h8_30
  let cells1 := updateMap cells (.base ⟨.wide, 0⟩) (2 * C)
  have hreal9 : RealizesLive cfg s9 heap live cells1 words := by
    have heq : cells (.bkz ⟨.bkzC, u⟩) + cells (.bkz ⟨.bkzC, u⟩) = 2 * C := by rw [hCu]; ring
    simpa only [cells1, heq, addLive, Bool.false_eq_true, ↓reduceIte] using hadd1.realizes
  have hcf_59 : ControlFrame s5 s9 heap := (CellControl64.of_memory hm58).trans hadd1.controls
  -- Stage 2 (`4119..4146`): `wide[1] := D - wide[0] = D - 2 * C`
  obtain ⟨s10, hc9, hpc10, hm9, hr10_21, hr10⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4119) (by omega)
    .x21 (by decide) (by unfold SLOT_TMP0; omega) p4.tail.head s9 hadd1.pc h9_29 ctx.acc
  have h10_21 : s10.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := hr10_21.trans ((hcf_59 SLOT_TMP0 (by unfold SLOT_TMP0; omega)).trans h5_t0')
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_18, hr11⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4120) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p5 s10 hpc10 h10_29 h10_21
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide) (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide) (by decide)).trans h10_30
  obtain ⟨s12, hc11, hpc12, hm11, hr12_19, hr12⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4133) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p6 s11 hpc11 h11_29
  have h12_18 : s12.getReg .x18 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr12 .x18 (by decide)).trans hr11_18
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide)).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hr12 .x30 (by decide)).trans h11_30
  obtain ⟨s13, hc12, hpc13, hm12, hr13_20, hr13⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4139) (by omega)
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
  obtain ⟨s14, cS1, hsub1, hcS1⟩ := call_add_sub_live (cfg := cfg) (regions := regions) true (caller := 4145) (by omega)
    p8.head s13 hpc13 hreal13 ctx.acc (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 0⟩) (.base ⟨.wide, 1⟩)
    hD_p trivial hW0_p trivial hW1_p (by intro h; cases h) (by intro h; cases h) h13_18 h13_19 hr13_20 m2 n2 rfl rfl (by change max m2 n2 + 1 ≤ 172720; omega)
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hsub1.registers .x29 (Or.inl rfl)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hsub1.registers .x30 (Or.inr rfl)).trans h13_30
  let cells2 := updateMap cells1 (.base ⟨.wide, 1⟩) (D - 2 * C)
  have hreal14 : RealizesLive cfg s14 heap live cells2 words := by
    have heq : cells1 (.base ⟨.determinant, pos + u + 1⟩) - cells1 (.base ⟨.wide, 0⟩) = D - 2 * C := by
      rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]; simp [cells1, updateMap, D, blockD1]
    simpa only [cells2, heq, addLive, ↓reduceIte] using hsub1.realizes
  have hcf_5_14 : ControlFrame s5 s14 heap := (hcf_59.trans (CellControl64.of_memory hm9_13)).trans hsub1.controls
  -- Stage 3 (`4146..4168`): `wide[2] := D + D = 2 * D`
  obtain ⟨s15, hc14, hpc15, hm14, hr15_21, hr15⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4146) (by omega)
    .x21 (by decide) (by unfold SLOT_TMP0; omega) p8.tail.head s14 hsub1.pc h14_29 ctx.acc
  have h15_21 : s15.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := hr15_21.trans ((hcf_5_14 SLOT_TMP0 (by unfold SLOT_TMP0; omega)).trans h5_t0')
  have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (hr15 .x29 (by decide)).trans h14_29
  have h15_30 : s15.getReg .x30 = s0.getReg .x30 := (hr15 .x30 (by decide)).trans h14_30
  obtain ⟨s16, hc15, hpc16, hm15, hr16_18, hr16⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4147) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p9 s15 hpc15 h15_29 h15_21
  have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide) (by decide)).trans h15_29
  have h16_30 : s16.getReg .x30 = s0.getReg .x30 := (hr16 .x30 (by decide) (by decide)).trans h15_30
  obtain ⟨s17, hc16, hpc17, hm16, hr17_19, hr17⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4160) (by omega)
    .x19 .x18 (by decide) 0 p10.head s16 hpc16
  have h17_19 : s17.getReg .x19 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := by rw [hr17_19, hr16_18]; change _ + 0#64 = _; exact BitVec.add_zero _
  have h17_18 : s17.getReg .x18 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr17 .x18 (by decide)).trans hr16_18
  have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 heap := (hr17 .x29 (by decide)).trans h16_29
  have h17_30 : s17.getReg .x30 = s0.getReg .x30 := (hr17 .x30 (by decide)).trans h16_30
  obtain ⟨s18, hc17, hpc18, hm17, hr18_20, hr18⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4161) (by omega)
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
  obtain ⟨s19, cA2, hadd2, hcA2⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4167) (by omega)
    p12.head s18 hpc18 hreal18 ctx.acc (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 2⟩)
    hD_p trivial hD_p trivial hW2_p (by intro h; cases h) (by intro h; cases h) h18_18 h18_19 hr18_20 m3 m3 rfl rfl (by change max m3 m3 + 1 ≤ 172720; omega)
  have h19_29 : s19.getReg .x29 = BitVec.ofNat 64 heap := (hadd2.registers .x29 (Or.inl rfl)).trans h18_29
  have h19_30 : s19.getReg .x30 = s0.getReg .x30 := (hadd2.registers .x30 (Or.inr rfl)).trans h18_30
  let cells3 := updateMap cells2 (.base ⟨.wide, 2⟩) (2 * D)
  have hreal19 : RealizesLive cfg s19 heap live cells3 words := by
    have heq : cells2 (.base ⟨.determinant, pos + u + 1⟩) + cells2 (.base ⟨.determinant, pos + u + 1⟩) = 2 * D := by
      rw [hnat2.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]; unfold D blockD1; ring
    simpa only [cells3, heq, addLive, Bool.false_eq_true, ↓reduceIte] using hadd2.realizes
  have hcf_5_19 : ControlFrame s5 s19 heap := (hcf_5_14.trans (CellControl64.of_memory hm14_18)).trans hadd2.controls
  -- Stage 4 (`4168..4188`): `wide[3] := wide[1].fdiv wide[2] = z0_rv D C`
  obtain ⟨s20, hc19, hpc20, hm19, hr20_18, hr20⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4168) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p13 s19 hadd2.pc h19_29
  have h20_29 : s20.getReg .x29 = BitVec.ofNat 64 heap := (hr20 .x29 (by decide)).trans h19_29
  have h20_30 : s20.getReg .x30 = s0.getReg .x30 := (hr20 .x30 (by decide)).trans h19_30
  obtain ⟨s21, hc20, hpc21, hm20, hr21_19, hr21⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4174) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p14 s20 hpc20 h20_29
  have h21_18 : s21.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr21 .x18 (by decide)).trans hr20_18
  have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 heap := (hr21 .x29 (by decide)).trans h20_29
  have h21_30 : s21.getReg .x30 = s0.getReg .x30 := (hr21 .x30 (by decide)).trans h20_30
  obtain ⟨s22, hc21, hpc22, hm21, hr22_20, hr22⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4180) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (baseCell_const_lt ⟨.wide, 3⟩ (by change 3 < 4; omega)) p15 s21 hpc21 h21_29
  have h22_18 : s22.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr22 .x18 (by decide)).trans h21_18
  have h22_19 : s22.getReg .x19 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr22 .x19 (by decide)).trans hr21_19
  have h22_29 : s22.getReg .x29 = BitVec.ofNat 64 heap := (hr22 .x29 (by decide)).trans h21_29
  have h22_30 : s22.getReg .x30 = s0.getReg .x30 := (hr22 .x30 (by decide)).trans h21_30
  obtain ⟨s23, hc22, hpc23, hm22, hr23_17, hr23⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4186) (by omega)
    .x17 .x29 (by decide) 512 p16.head s22 hpc22
  have h23_17 : s23.getReg .x17 = BitVec.ofNat 64 (heap + 512) := by
    rw [hr23_17, h22_29]
    have h512 : signExtend12 (512 : BitVec 12) = BitVec.ofNat 64 512 := by decide
    rw [h512]; exact bv_add_nat
  have h23_18 : s23.getReg .x18 = Cell.pointer heap ⟨.wide, 1⟩ := (hr23 .x18 (by decide)).trans h22_18
  have h23_19 : s23.getReg .x19 = Cell.pointer heap ⟨.wide, 2⟩ := (hr23 .x19 (by decide)).trans h22_19
  have h23_20 : s23.getReg .x20 = Cell.pointer heap ⟨.wide, 3⟩ := (hr23 .x20 (by decide)).trans hr22_20
  have h23_29 : s23.getReg .x29 = BitVec.ofNat 64 heap := (hr23 .x29 (by decide)).trans h22_29
  have h23_30 : s23.getReg .x30 = s0.getReg .x30 := (hr23 .x30 (by decide)).trans h22_30
  have hm19_23 : s23.mem = s19.mem := hm22.trans (hm21.trans (hm20.trans hm19))
  have hreal23 := hreal19.of_mem_eq hm19_23
  let nf := Digit32Cell.usedLength s23 (Cell.pointer heap ⟨.wide, 1⟩)
  let mf := Digit32Cell.usedLength s23 (Cell.pointer heap ⟨.wide, 2⟩)
  have hnf_le : nf ≤ L + 2 := by
    apply hreal23.usedLength_le hW1_p trivial (by omega)
    have hne : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by decide
    simp only [cells3, cells2, updateMap, hne, ↓reduceIte]; exact hDm2C_nat
  have hmf_le : mf ≤ L + 1 := by
    apply hreal23.usedLength_le hW2_p trivial (by omega)
    simp only [cells3, updateMap, ↓reduceIte]; exact h2D_nat
  have hpos_2D : 0 < cells3 (.base ⟨.wide, 2⟩) := by simp only [cells3, updateMap, ↓reduceIte]; omega
  obtain ⟨s24, fs, fc, hfl, hfs_le, hfc_le⟩ := call_floor_base_live (cfg := cfg) (regions := regions) (caller := 4187) (by omega)
    p16.tail.head s23 hpc23 hreal23 ctx.acc ⟨.wide, 1⟩ ⟨.wide, 2⟩ ⟨.wide, 3⟩
    (by change 1 < 4; omega) (by change 2 < 4; omega) (by change 3 < 4; omega)
    (by decide) (by decide) h23_18 h23_19 h23_20 h23_17 nf mf rfl rfl (by change nf ≤ 172720; omega) hpos_2D
  have h24_29 : s24.getReg .x29 = BitVec.ofNat 64 heap := (hfl.registers .x29 (Or.inl rfl)).trans h23_29
  have h24_30 : s24.getReg .x30 = s0.getReg .x30 := (hfl.registers .x30 (Or.inr rfl)).trans h23_30
  let cells4 := updateMap cells3 (.base ⟨.wide, 3⟩) (z0_rv D C)
  have hreal24 : RealizesLive cfg s24 heap live cells4 words := by
    have heq : (cells3 (.base ⟨.wide, 1⟩)).fdiv (cells3 (.base ⟨.wide, 2⟩)) = z0_rv D C := by
      have hne : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by decide
      simp only [cells3, cells2, updateMap, hne, ↓reduceIte]; rfl
    simpa only [cells4, heq] using hfl.realizes
  have hcf_5_24 : ControlFrame s5 s24 heap := (hcf_5_19.trans (CellControl64.of_memory hm19_23)).trans hfl.controls
  -- Stage 5 (`4188..4231`): `bkzZ[u] := z0_rv`, `bkzSmall[0] := z0_rv`
  obtain ⟨s25, hc24, hpc25, hm24, hr25_18, hr25⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4188) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (baseCell_const_lt ⟨.wide, 3⟩ (by change 3 < 4; omega)) p17 s24 hfl.pc h24_29
  have h25_29 : s25.getReg .x29 = BitVec.ofNat 64 heap := (hr25 .x29 (by decide)).trans h24_29
  have h25_30 : s25.getReg .x30 = s0.getReg .x30 := (hr25 .x30 (by decide)).trans h24_30
  have hreal25 := hreal24.of_mem_eq hm24
  have hsm_z0 : Digit32Cell.usedLength s25 ((AnyCell.base ⟨.wide, 3⟩).pointer cfg heap) ≤ 2 := by
    apply hreal25.usedLength_le hW3_p trivial (by omega)
    simp only [cells4, updateMap, ↓reduceIte]; exact hz0_nat
  obtain ⟨s26, cOut, hc25, hcOut_le, hpc26, hreal26, hcf26, h26_22, h26_29', h26_30'⟩ :=
    cellX18ToInt64_live (cfg := cfg) (regions := regions) (cur := 4194) (by omega)
      .x22 (by decide) (by decide) (by decide) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzScalarTmp)
      p18 s25 hpc25 h25_29 hreal25 ctx.acc (.base ⟨.wide, 3⟩) hW3_p trivial hr25_18 hsm_z0
  have h26_22' : s26.getReg .x22 = BitVec.ofInt 64 (z0_rv D C) := by simpa [cells4, updateMap] using h26_22
  have h26_29 : s26.getReg .x29 = BitVec.ofNat 64 heap := h26_29'.trans h25_29
  have h26_30 : s26.getReg .x30 = s0.getReg .x30 := h26_30'.trans h25_30
  let words1 := updateMap words ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (z0_rv D C))
  have hreal26' : RealizesLive cfg s26 heap live cells4 words1 := by
    simpa only [words1, cells4, updateMap, ↓reduceIte] using hreal26
  have hcf_5_26 : ControlFrame s5 s26 heap := (hcf_5_24.trans (CellControl64.of_memory hm24)).trans hcf26
  obtain ⟨s27, hc26, hpc27, hm26, hr27_21, hr27⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4208) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p19.head s26 hpc26 h26_29 ctx.acc
  have h27_21 : s27.getReg .x21 = BitVec.ofNat 64 u :=
    hr27_21.trans ((hcf_5_26 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl_05 SLOT_U (by unfold SLOT_U; omega)).trans hU))
  have h27_22 : s27.getReg .x22 = BitVec.ofInt 64 (z0_rv D C) := (hr27 .x22 (by decide)).trans h26_22'
  have h27_29 : s27.getReg .x29 = BitVec.ofNat 64 heap := (hr27 .x29 (by decide)).trans h26_29
  have h27_30 : s27.getReg .x30 = s0.getReg .x30 := (hr27 .x30 (by decide)).trans h26_30
  obtain ⟨s28, hc27, hpc28, hm27, hr28_20, hr28⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4209) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzZ) (by have := ctx.sLe; have := ctx.beta_le_256; omega) p20 s27 hpc27 h27_29 h27_21
  have h28_22 : s28.getReg .x22 = BitVec.ofInt 64 (z0_rv D C) := (hr28 .x22 (by decide) (by decide)).trans h27_22
  have h28_29 : s28.getReg .x29 = BitVec.ofNat 64 heap := (hr28 .x29 (by decide) (by decide)).trans h27_29
  have h28_30 : s28.getReg .x30 = s0.getReg .x30 := (hr28 .x30 (by decide) (by decide)).trans h27_30
  obtain ⟨s29, hc28, hpc29, hreal29, hcf29, hr29⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4217) (by omega)
    .x20 .x22 p21.head s28 hpc28 ((hreal26'.of_mem_eq hm26).of_mem_eq hm27) ctx.acc ⟨.bkzZ, u⟩ hZu_p hr28_20
  have h29_29 : s29.getReg .x29 = BitVec.ofNat 64 heap := (hr29 .x29).trans h28_29
  have h29_30 : s29.getReg .x30 = s0.getReg .x30 := (hr29 .x30).trans h28_30
  let words2 := updateMap words1 ⟨.bkzZ, u⟩ (BitVec.ofInt 64 (z0_rv D C))
  have hreal29' : RealizesLive cfg s29 heap live cells4 words2 := by
    simpa only [words2, h28_22] using hreal29
  obtain ⟨s30, hc29, hpc30, hm29, hr30_18, hr30⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 4218) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.bkzScalarTmp.base cfg) 0 (bkzWord_const_lt cfg ctx.cfgValid ⟨.bkzScalarTmp, 0⟩ hTmp_p) p22 s29 hpc29 h29_29
  have h30_29 : s30.getReg .x29 = BitVec.ofNat 64 heap := (hr30 .x29 (by decide)).trans h29_29
  have h30_30 : s30.getReg .x30 = s0.getReg .x30 := (hr30 .x30 (by decide)).trans h29_30
  obtain ⟨s31, hc30, hpc31, hm30, hr31_20, hr31⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4224) (by omega)
    .x20 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
    (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzSmall, 0⟩ hSm0_p) p23 s30 hpc30 h30_29
  have h31_18 : s31.getReg .x18 = (BkzWord.mk .bkzScalarTmp 0).address cfg heap := (hr31 .x18 (by decide)).trans hr30_18
  have h31_29 : s31.getReg .x29 = BitVec.ofNat 64 heap := (hr31 .x29 (by decide)).trans h30_29
  have h31_30 : s31.getReg .x30 = s0.getReg .x30 := (hr31 .x30 (by decide)).trans h30_30
  obtain ⟨s32, hin⟩ := call_input_word_live (cfg := cfg) (regions := regions) (caller := 4230) (by omega)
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
  -- Stage 6 (`4231..4285`): `wide[0] := bkzSmall[0] * D`; `wide[1] := wide[0] + bkzC[u] = D * z0_rv + C`
  obtain ⟨s33, hc32, hpc33, hm32, hr33_18, hr33⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4231) (by omega)
    .x18 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
    (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzSmall, 0⟩ hSm0_p) p25 s32 hin.pc h32_29
  have h33_29 : s33.getReg .x29 = BitVec.ofNat 64 heap := (hr33 .x29 (by decide)).trans h32_29
  have h33_30 : s33.getReg .x30 = s0.getReg .x30 := (hr33 .x30 (by decide)).trans h32_30
  obtain ⟨s34, hc33, hpc34, hm33, hr34_21, hr34⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4237) (by omega)
    .x21 (by decide) (by unfold SLOT_TMP0; omega) p26.head s33 hpc33 h33_29 ctx.acc
  have h34_21 : s34.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := hr34_21.trans ((congrFun hm32 _).trans ((hcf_5_32 SLOT_TMP0 (by unfold SLOT_TMP0; omega)).trans h5_t0'))
  have h34_18 : s34.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr34 .x18 (by decide)).trans hr33_18
  have h34_29 : s34.getReg .x29 = BitVec.ofNat 64 heap := (hr34 .x29 (by decide)).trans h33_29
  have h34_30 : s34.getReg .x30 = s0.getReg .x30 := (hr34 .x30 (by decide)).trans h33_30
  obtain ⟨s35, hc34, hpc35, hm34, hr35_19, hr35⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4238) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p27 s34 hpc34 h34_29 h34_21
  have h35_18 : s35.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr35 .x18 (by decide) (by decide)).trans h34_18
  have h35_29 : s35.getReg .x29 = BitVec.ofNat 64 heap := (hr35 .x29 (by decide) (by decide)).trans h34_29
  have h35_30 : s35.getReg .x30 = s0.getReg .x30 := (hr35 .x30 (by decide) (by decide)).trans h34_30
  obtain ⟨s36, hc35, hpc36, hm35, hr36_20, hr36⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4251) (by omega)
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
  obtain ⟨s37, ms4, mc4, hmul, hms4_le, hmc4_le⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4257) (by omega)
    p29.head s36 hpc36 hreal36 ctx.acc (.bkz ⟨.bkzSmall, 0⟩) (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 0⟩)
    hSm0_p (Or.inr rfl) hD_p trivial hW0_p (by intro h; cases h) (by intro h; cases h) h36_18 h36_19 hr36_20 m4 n4 rfl rfl (by change m4 + n4 ≤ 172720; omega)
  have h37_29 : s37.getReg .x29 = BitVec.ofNat 64 heap := (hmul.registers .x29 (Or.inl rfl)).trans h36_29
  have h37_30 : s37.getReg .x30 = s0.getReg .x30 := (hmul.registers .x30 (Or.inr rfl)).trans h36_30
  let cells6 := updateMap cells5 (.base ⟨.wide, 0⟩) (D * z0_rv D C)
  have hreal37 : RealizesLive cfg s37 heap live1 cells6 words2 := by
    have heq : cells5 (.bkz ⟨.bkzSmall, 0⟩) * cells5 (.base ⟨.determinant, pos + u + 1⟩) = D * z0_rv D C := by
      rw [hnat5.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]
      simp only [cells5, updateMap, ↓reduceIte]; unfold D blockD1; ring
    simpa only [cells6, heq, addLive] using hmul.realizes
  have hcf_5_37 : ControlFrame s5 s37 heap := (hcf_5_32.trans (CellControl64.of_memory hm32_36)).trans hmul.controls
  obtain ⟨s38, hc37, hpc38, hm37, hr38_18, hr38⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4258) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p30 s37 hmul.pc h37_29
  have h38_29 : s38.getReg .x29 = BitVec.ofNat 64 heap := (hr38 .x29 (by decide)).trans h37_29
  have h38_30 : s38.getReg .x30 = s0.getReg .x30 := (hr38 .x30 (by decide)).trans h37_30
  obtain ⟨s39, hc38, hpc39, hm38, hr39_21, hr39⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4264) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p31.head s38 hpc38 h38_29 ctx.acc
  have h39_21 : s39.getReg .x21 = BitVec.ofNat 64 u :=
    hr39_21.trans ((congrFun hm37 _).trans ((hcf_5_37 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl_05 SLOT_U (by unfold SLOT_U; omega)).trans hU)))
  have h39_18 : s39.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr39 .x18 (by decide)).trans hr38_18
  have h39_29 : s39.getReg .x29 = BitVec.ofNat 64 heap := (hr39 .x29 (by decide)).trans h38_29
  have h39_30 : s39.getReg .x30 = s0.getReg .x30 := (hr39 .x30 (by decide)).trans h38_30
  obtain ⟨s40, hc39, hpc40, hm39, hr40_19, hr40⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4265) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
    (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzC) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzC) p32 s39 hpc39 h39_29 h39_21
  have h40_18 : s40.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr40 .x18 (by decide) (by decide)).trans h39_18
  have h40_29 : s40.getReg .x29 = BitVec.ofNat 64 heap := (hr40 .x29 (by decide) (by decide)).trans h39_29
  have h40_30 : s40.getReg .x30 = s0.getReg .x30 := (hr40 .x30 (by decide) (by decide)).trans h39_30
  obtain ⟨s41, hc40, hpc41, hm40, hr41_20, hr41⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4278) (by omega)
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
  obtain ⟨s42, cA3, hadd3, hcA3⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4284) (by omega)
    p34.head s41 hpc41 hreal41 ctx.acc (.base ⟨.wide, 0⟩) (.bkz ⟨.bkzC, u⟩) (.base ⟨.wide, 1⟩)
    hW0_p trivial hCu_p (Or.inl hLiveCu) hW1_p (by intro h; cases h) (by intro h; cases h) h41_18 h41_19 hr41_20 m5 n5 rfl rfl (by change max m5 n5 + 1 ≤ 172720; omega)
  have h42_29 : s42.getReg .x29 = BitVec.ofNat 64 heap := (hadd3.registers .x29 (Or.inl rfl)).trans h41_29
  have h42_30 : s42.getReg .x30 = s0.getReg .x30 := (hadd3.registers .x30 (Or.inr rfl)).trans h41_30
  let cells7 := updateMap cells6 (.base ⟨.wide, 1⟩) (D * z0_rv D C + C)
  have hreal42 : RealizesLive cfg s42 heap live1 cells7 words2 := by
    have heq : cells6 (.base ⟨.wide, 0⟩) + cells6 (.bkz ⟨.bkzC, u⟩) = D * z0_rv D C + C := by
      rw [hc6_Cu]; simp [cells6, updateMap]
    simpa only [cells7, heq, addLive, Bool.false_eq_true, ↓reduceIte] using hadd3.realizes
  have hcf_5_42 : ControlFrame s5 s42 heap := (hcf_5_37.trans (CellControl64.of_memory hm37_41)).trans hadd3.controls
  -- Stage 7 (`4285..4312`): `isPositiveX20` on `wide[1]`, `bkzStep[u] := s0_rv D C`
  obtain ⟨s43, hc42, hpc43, hm42, hr43_20, hr43⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4285) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p35 s42 hadd3.pc h42_29
  have h43_29 : s43.getReg .x29 = BitVec.ofNat 64 heap := (hr43 .x29 (by decide)).trans h42_29
  have h43_30 : s43.getReg .x30 = s0.getReg .x30 := (hr43 .x30 (by decide)).trans h42_30
  obtain ⟨s44, hc43, hpc44, hm43, hr44_2, hr44⟩ := ex_isPos (cfg := cfg) (regions := regions) (start := 4291) (by omega)
    p36 s43 hpc43 (hreal42.of_mem_eq hm42) ctx.acc (.base ⟨.wide, 1⟩) hW1_p trivial hr43_20
  have h44_2 : s44.getReg .x2 = (if 0 < D * z0_rv D C + C then 1 else 0) := by simpa [cells7, updateMap] using hr44_2
  have h44_29 : s44.getReg .x29 = BitVec.ofNat 64 heap := (hr44 .x29 (by decide)).trans h43_29
  have h44_30 : s44.getReg .x30 = s0.getReg .x30 := (hr44 .x30 (by decide)).trans h43_30
  obtain ⟨s45, hc44, hpc45, hm44, hr45_2, hr45⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4299) (by omega)
    .x2 .x2 .x2 (by decide) p37.head s44 hpc44
  have h45_29 : s45.getReg .x29 = BitVec.ofNat 64 heap := (hr45 .x29 (by decide)).trans h44_29
  have h45_30 : s45.getReg .x30 = s0.getReg .x30 := (hr45 .x30 (by decide)).trans h44_30
  obtain ⟨s46, hc45, hpc46, hm45, hr46_3, hr46⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4300) (by omega)
    .x3 .x0 (by decide) 1 p37.tail.head s45 hpc45
  have h46_3 : s46.getReg .x3 = BitVec.ofNat 64 1 := by rw [hr46_3, getReg_x0]; decide
  have h46_2 : s46.getReg .x2 = s44.getReg .x2 + s44.getReg .x2 := (hr46 .x2 (by decide)).trans hr45_2
  have h46_29 : s46.getReg .x29 = BitVec.ofNat 64 heap := (hr46 .x29 (by decide)).trans h45_29
  have h46_30 : s46.getReg .x30 = s0.getReg .x30 := (hr46 .x30 (by decide)).trans h45_30
  obtain ⟨s47, hc46, hpc47, hm46, hr47_3, hr47⟩ := ex_sub (whole := bkzImage cfg) (regions := regions) (idx := 4301) (by omega)
    .x3 .x3 .x2 (by decide) p37.tail.tail.head s46 hpc46
  have h47_3 : s47.getReg .x3 = BitVec.ofInt 64 (s0_rv D C) := by
    rw [hr47_3, h46_3, h46_2, h44_2]; exact bv_ofInt_s0_from_isPos (0 < D * z0_rv D C + C)
  have h47_29 : s47.getReg .x29 = BitVec.ofNat 64 heap := (hr47 .x29 (by decide)).trans h46_29
  have h47_30 : s47.getReg .x30 = s0.getReg .x30 := (hr47 .x30 (by decide)).trans h46_30
  have hm42_47 : s47.mem = s42.mem := hm46.trans (hm45.trans (hm44.trans (hm43.trans hm42)))
  obtain ⟨s48, hc47, hpc48, hm47, hr48_21, hr48⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4302) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p37.tail.tail.tail.head s47 hpc47 h47_29 ctx.acc
  have h48_21 : s48.getReg .x21 = BitVec.ofNat 64 u :=
    hr48_21.trans ((congrFun hm42_47 _).trans ((hcf_5_42 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl_05 SLOT_U (by unfold SLOT_U; omega)).trans hU)))
  have h48_3 : s48.getReg .x3 = BitVec.ofInt 64 (s0_rv D C) := (hr48 .x3 (by decide)).trans h47_3
  have h48_29 : s48.getReg .x29 = BitVec.ofNat 64 heap := (hr48 .x29 (by decide)).trans h47_29
  have h48_30 : s48.getReg .x30 = s0.getReg .x30 := (hr48 .x30 (by decide)).trans h47_30
  obtain ⟨s49, hc48, hpc49, hm48, hr49_20, hr49⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4303) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzStep.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzStep) (by have := ctx.sLe; have := ctx.beta_le_256; omega) p38 s48 hpc48 h48_29 h48_21
  have h49_3 : s49.getReg .x3 = BitVec.ofInt 64 (s0_rv D C) := (hr49 .x3 (by decide) (by decide)).trans h48_3
  have h49_29 : s49.getReg .x29 = BitVec.ofNat 64 heap := (hr49 .x29 (by decide) (by decide)).trans h48_29
  have h49_30 : s49.getReg .x30 = s0.getReg .x30 := (hr49 .x30 (by decide) (by decide)).trans h48_30
  have hm42_49 : s49.mem = s42.mem := hm48.trans (hm47.trans hm42_47)
  obtain ⟨s50, hc49, hpc50, hreal50, hcf50, hr50⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4311) (by omega)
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
  have hfl_b : Digit32Floor.budget nf mf ≤ 30 * (L + 3) * (L + 3) + 125 * (L + 3) + 230 := by
    unfold Digit32Floor.budget
    have hsub_le : nf - mf + 1 ≤ L + 3 := by omega
    have hmul_fl : (nf - mf + 1) * (30 * mf + 87) ≤ (L + 3) * (30 * (L + 3) + 87) :=
      Nat.mul_le_mul hsub_le (by omega)
    have hexp : (L + 3) * (30 * (L + 3) + 87) = 30 * (L + 3) * (L + 3) + 87 * (L + 3) := by ring
    omega
  have hmul_b : 14 * m4 * n4 ≤ 28 * (L + 3) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm4_le) hn4_le; omega
  have hbound_s : 260 + cA1 + cS1 + cA2 + fs + cOut + ms4 + cA3 ≤ blk08CyclesBoundAt L := by
    unfold blk08CyclesBoundAt; omega
  have hbound_c : 260 + cA1 + cS1 + cA2 + fc + cOut + mc4 + cA3 ≤ blk08CyclesBoundAt L := by
    unfold blk08CyclesBoundAt; omega
  let wordsF := updateMap words2 ⟨.bkzStep, u⟩ (BitVec.ofInt 64 (s0_rv D C))
  have hbnw : BaseNonWideEq cells cells7 :=
    ((((BaseNonWideEq.update_wide.trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide).trans
      BaseNonWideEq.update_wide).trans BaseNonWideEq.update_bkz).trans
      (BaseNonWideEq.update_wide.trans BaseNonWideEq.update_wide)
  refine ⟨s50, _, _, live1, cells7, wordsF, hcps_all, by omega, by omega, hpc50,
    by simpa only [wordsF, h49_3] using hreal50, fun _ h => Or.inl h, hbnw,
    by simp [cells7, updateMap, D],
    fun bc hne => by
      have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := fun heq => hne (AnyCell.bkz.inj heq)
      simp only [cells7, cells6, cells5, cells4, cells3, cells2, cells1, updateMap, reduceCtorEq, h, ↓reduceIte],
    by
      have hne : (⟨.bkzZ, u⟩ : BkzWord) ≠ ⟨.bkzStep, u⟩ := by intro h; cases h
      simp only [wordsF, words2, updateMap, hne, ↓reduceIte, D],
    by simp [wordsF, updateMap, D],
    fun bw h1 h2 h3 => by
      have h4 : bw ≠ ⟨.bkzScalarTmp, 0⟩ := fun heq => h3 (by rw [heq])
      simp only [wordsF, words2, words1, updateMap, h1, h2, h4, ↓reduceIte],
    hsl_05.trans (SlotsBelowEq.of_controlFrame (by omega) ((hcf_5_42.trans (CellControl64.of_memory hm42_49)).trans hcf50)),
    ((hr50 .x29).trans h49_29).trans h29.symm, (hr50 .x30).trans h49_30⟩

/-! ### Block 9: `blk09_enumTestN` (`4312..4442`) -/

def blk09CyclesBoundAt (L M : Nat) : Nat :=
  14 * (2 * L + 4) * M + 14 * (L + 2) * (L + 2) + 140 * (M + 2 * L + 8) + 600

theorem blk09_enumTestN_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (Nval pPrev bud : Int)
    (hN_nat : Nval.natAbs < 2 ^ (32 * (detLimbAt cfg.maxDim (pos + u + 1) + 2)))
    (hpPrev_nn : 0 ≤ pPrev)
    (hpPrev_lt : pPrev < (2 : Int) ^ (32 * blockLimbAt cfg pos stop))
    (hbud_nn : 0 ≤ bud)
    (hbud_lt : bud < (2 : Int) ^ (32 * blockLimbAt cfg pos stop))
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
      bs ≤ blk09CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) (blockLimbAt cfg pos stop) ∧
      bc ≤ blk09CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) (blockLimbAt cfg pos stop) ∧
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
  have _hβ256 := ctx.beta_le_256
  have hm256 := ctx.maxDim_le_256
  have hs_ge2 := ctx.s_ge_two
  set s := stop - pos
  set L := detLimbAt cfg.maxDim (pos + u + 1)
  set M := blockLimbAt cfg pos stop
  have hL_pos : 0 < L := detLimbAt_pos cfg.maxDim (pos + u + 1)
  have hL_le_bound : L ≤ detLimbBound cfg :=
    detLimbAt_le_bound hm256 (by have := ctx.stopLe; have := ctx.kLe; omega)
  have hL_le : L ≤ 1345 := hL_le_bound.trans (detLimbBound_le_1345 hm256)
  have hM_pos : 0 < M := blockLimbAt_pos cfg pos stop
  have hM_le_unif : M ≤ (s + 1) * detLimbBound cfg :=
    blockLimbAt_le_uniform hm256 (by have := ctx.posLt; omega) (by have := ctx.stopLe; have := ctx.kLe; omega)
  have hcapP := capP_ge hm256
  have hwide := wide_ge_capP ctx.cfgValid
  have hdet_le := detLimbBound_le_1345 hm256
  let W := rvWeight sState pos stop ctx.stopLe ⟨u, hus⟩
  let newP := pPrev + W * Nval ^ 2
  have hW_pos : 0 < W :=
    (rvWeight_bounds hm256 ctx.kLe ctx.posLt ctx.stopLe ctx.boundary ctx.detPow ⟨u, hus⟩).1
  have hW_lt : W < (2 : Int) ^ (32 * M) :=
    rvWeight_lt_blockLimbAt hm256 ctx.kLe ctx.posLt ctx.stopLe ctx.boundary ctx.detPow ⟨u, hus⟩
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4318) (by unfold IDX_ENUM_TEST_N; rw [len_loadCellPtrConst])
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4319) rfl
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4325) (by rw [len_loadCellPtrConst])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4327) rfl
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4340) (by rw [len_loadCellPtrReg])
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 4346) (by rw [len_loadCellPtrConst])
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 4352) (by rw [len_loadCellPtrConst])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 4355) rfl
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 4368) (by rw [len_loadCellPtrReg])
  have ⟨p9, hslices⟩ := hslices.seq_cons_eq (next := 4374) (by rw [len_loadCellPtrConst])
  have ⟨p10, hslices⟩ := hslices.seq_cons_eq (next := 4380) (by rw [len_loadCellPtrConst])
  have ⟨p11, hslices⟩ := hslices.seq_cons_eq (next := 4381) rfl
  have ⟨p12, hslices⟩ := hslices.seq_cons_eq (next := 4387) (by rw [len_loadCellPtrConst])
  have ⟨p13, hslices⟩ := hslices.seq_cons_eq (next := 4393) (by rw [len_loadCellPtrConst])
  have ⟨p14, hslices⟩ := hslices.seq_cons_eq (next := 4399) (by rw [len_loadCellPtrConst])
  have ⟨p15, hslices⟩ := hslices.seq_cons_eq (next := 4400) rfl
  have ⟨p16, hslices⟩ := hslices.seq_cons_eq (next := 4406) (by rw [len_loadCellPtrConst])
  have ⟨p17, hslices⟩ := hslices.seq_cons_eq (next := 4413) (by rw [len_isNegativeX20])
  have ⟨p18, hslices⟩ := hslices.seq_cons_eq (next := 4415) (by rw [len_gateEq])
  have ⟨p19, hslices⟩ := hslices.seq_cons_eq (next := 4416) rfl
  have ⟨p20, hslices⟩ := hslices.seq_cons_eq (next := 4418) (by rw [len_gateNe])
  have ⟨p21, hslices⟩ := hslices.seq_cons_eq (next := 4424) (by rw [len_loadCellPtrConst])
  have ⟨p22, hslices⟩ := hslices.seq_cons_eq (next := 4437) (by rw [len_loadCellPtrReg])
  have ⟨p23, _⟩ := hslices.seq_cons_eq (next := 4442) rfl
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  have hW2_p : (AnyCell.base ⟨.wide, 2⟩).placed cfg := by change 2 < 4; omega
  have hW3_p : (AnyCell.base ⟨.wide, 3⟩).placed cfg := by change 3 < 4; omega
  have hWu_p : (AnyCell.bkz ⟨.bkzW, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hPu1_p : (AnyCell.bkz ⟨.bkzPartial, u + 1⟩).placed cfg := by change u + 1 < cfg.beta + 1; have := ctx.sLe; omega
  have hPu_p : (AnyCell.bkz ⟨.bkzPartial, u⟩).placed cfg := by change u < cfg.beta + 1; have := ctx.sLe; omega
  have hBud_p : (AnyCell.bkz ⟨.bkzBudget, 0⟩).placed cfg := by change 0 < 1; omega
  -- Stage 1 (`4312..4326`): `wide[2] := wide[1] * wide[1] = Nval^2`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4312) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p0 s0 hpc h29
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_19, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4318) (by omega)
    .x19 .x18 (by decide) 0 p1.head s1 hpc1
  have h2_19 : s2.getReg .x19 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := by rw [hr2_19, hr1_18]; change _ + 0#64 = _; exact BitVec.add_zero _
  have h2_18 : s2.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr2 .x18 (by decide)).trans hr1_18
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hm2, hr3_20, hr3⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4319) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p2 s2 hpc2 h2_29
  have h3_18 : s3.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr3 .x18 (by decide)).trans h2_18
  have h3_19 : s3.getReg .x19 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr3 .x19 (by decide)).trans h2_19
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  have hreal3 := hreal.of_mem_eq hm03
  let m1 := Digit32Cell.usedLength s3 ((AnyCell.base ⟨.wide, 1⟩).pointer cfg heap)
  have hm1_le : m1 ≤ L + 2 := hreal3.usedLength_le hW1_p trivial (by omega) (by rw [hW1]; exact hN_nat)
  obtain ⟨s4, ms1, mc1, hmul1, hms1, hmc1⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4325) (by omega)
    p3.head s3 hpc3 hreal3 ctx.acc (.base ⟨.wide, 1⟩) (.base ⟨.wide, 1⟩) (.base ⟨.wide, 2⟩)
    hW1_p trivial hW1_p trivial hW2_p (by decide) (by decide) h3_18 h3_19 hr3_20 m1 m1 rfl rfl (by change m1 + m1 ≤ 172720; omega)
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hmul1.registers .x29 (Or.inl rfl)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hmul1.registers .x30 (Or.inr rfl)).trans h3_30
  let cells1 := updateMap cells (.base ⟨.wide, 2⟩) (Nval ^ 2)
  have hreal4 : RealizesLive cfg s4 heap live cells1 words := by
    have heq : cells (.base ⟨.wide, 1⟩) * cells (.base ⟨.wide, 1⟩) = Nval ^ 2 := by rw [hW1, pow_two]
    simpa only [cells1, heq, addLive] using hmul1.realizes
  have hcf_04 : ControlFrame s0 s4 heap := (CellControl64.of_memory hm03).trans hmul1.controls
  -- Stage 2 (`4326..4353`): `wide[0] := bkzW[u] * wide[2] = W * Nval^2`
  obtain ⟨s5, hc4, hpc5, hm4, hr5_21, hr5⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4326) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p3.tail.head s4 hmul1.pc h4_29 ctx.acc
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 u := hr5_21.trans ((hcf_04 SLOT_U (by unfold SLOT_U; omega)).trans hU)
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_18, hr6⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4327) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg)
    (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzW) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzW) p4 s5 hpc5 h5_29 h5_21
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide) (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide) (by decide)).trans h5_30
  obtain ⟨s7, hc6, hpc7, hm6, hr7_19, hr7⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4340) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p5 s6 hpc6 h6_29
  have h7_18 : s7.getReg .x18 = (AnyCell.bkz ⟨.bkzW, u⟩).pointer cfg heap := (hr7 .x18 (by decide)).trans hr6_18
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨s8, hc7, hpc8, hm7, hr8_20, hr8⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4346) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p6 s7 hpc7 h7_29
  have h8_18 : s8.getReg .x18 = (AnyCell.bkz ⟨.bkzW, u⟩).pointer cfg heap := (hr8 .x18 (by decide)).trans h7_18
  have h8_19 : s8.getReg .x19 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr8 .x19 (by decide)).trans hr7_19
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  have hm48 : s8.mem = s4.mem := hm7.trans (hm6.trans (hm5.trans hm4))
  have hreal8 := hreal4.of_mem_eq hm48
  let m2 := Digit32Cell.usedLength s8 ((AnyCell.bkz ⟨.bkzW, u⟩).pointer cfg heap)
  let n2 := Digit32Cell.usedLength s8 ((AnyCell.base ⟨.wide, 2⟩).pointer cfg heap)
  have hm2_le : m2 ≤ M := by
    apply hreal8.usedLength_le hWu_p hLiveWu hM_pos
    simp only [cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hWu]
    exact natAbs_lt_two_pow_of_pos_lt hW_pos hW_lt
  have hn2_le : n2 ≤ 2 * L + 4 := by
    apply hreal8.usedLength_le hW2_p trivial (by omega)
    simp only [cells1, updateMap, ↓reduceIte, pow_two, Int.natAbs_mul]
    calc Nval.natAbs * Nval.natAbs < 2 ^ (32 * (L + 2)) * 2 ^ (32 * (L + 2)) := Nat.mul_lt_mul'' hN_nat hN_nat
      _ = 2 ^ (32 * (2 * L + 4)) := by rw [← Nat.pow_add]; congr 1; ring
  have hfits2 : m2 + n2 ≤ (AnyCell.base ⟨.wide, 0⟩).capacity cfg := by
    change m2 + n2 ≤ Kind.wide.capacity
    have : Kind.wide.capacity = 172720 := rfl
    have : (s + 1) * detLimbBound cfg ≤ 73 * 1345 :=
      Nat.mul_le_mul (by have := ctx.sLe; have := ctx.cfgValid.2.2.2.1; omega) hdet_le
    omega
  obtain ⟨s9, ms2, mc2, hmul2, hms2, hmc2⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4352) (by omega)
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
  -- Stage 3 (`4353..4381`): `wide[2] := bkzPartial[u + 1] + wide[0] = newP`
  obtain ⟨s10, hc9, hpc10, hm9, hr10_21, hr10⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4353) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p7.tail.head s9 hmul2.pc h9_29 ctx.acc
  have h10_21 : s10.getReg .x21 = BitVec.ofNat 64 u := hr10_21.trans ((hcf_09 SLOT_U (by unfold SLOT_U; omega)).trans hU)
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_21, hr11⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4354) (by omega)
    .x21 .x21 (by decide) 1 p7.tail.tail.head s10 hpc10
  have h11_21 : s11.getReg .x21 = BitVec.ofNat 64 (u + 1) := by rw [hr11_21, h10_21]; exact bv_add_one
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  obtain ⟨s12, hc11, hpc12, hm11, hr12_18, hr12⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4355) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg)
    (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzPartial) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzPartial) p8 s11 hpc11 h11_29 h11_21
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide) (by decide)).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hr12 .x30 (by decide) (by decide)).trans h11_30
  obtain ⟨s13, hc12, hpc13, hm12, hr13_19, hr13⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4368) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p9 s12 hpc12 h12_29
  have h13_18 : s13.getReg .x18 = (AnyCell.bkz ⟨.bkzPartial, u + 1⟩).pointer cfg heap := (hr13 .x18 (by decide)).trans hr12_18
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide)).trans h12_29
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 := (hr13 .x30 (by decide)).trans h12_30
  obtain ⟨s14, hc13, hpc14, hm13, hr14_20, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4374) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p10 s13 hpc13 h13_29
  have h14_18 : s14.getReg .x18 = (AnyCell.bkz ⟨.bkzPartial, u + 1⟩).pointer cfg heap := (hr14 .x18 (by decide)).trans h13_18
  have h14_19 : s14.getReg .x19 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr14 .x19 (by decide)).trans hr13_19
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29 (by decide)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hr14 .x30 (by decide)).trans h13_30
  have hm9_14 : s14.mem = s9.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))
  have hreal14 := hreal9.of_mem_eq hm9_14
  let m3 := Digit32Cell.usedLength s14 ((AnyCell.bkz ⟨.bkzPartial, u + 1⟩).pointer cfg heap)
  let n3 := Digit32Cell.usedLength s14 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
  have hm3_le : m3 ≤ M := by
    apply hreal14.usedLength_le hPu1_p hLiveP hM_pos
    simp only [cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hP]
    exact natAbs_lt_two_pow_of_nonneg_lt hpPrev_nn hpPrev_lt
  have hWN_nat : (W * Nval ^ 2).natAbs < 2 ^ (32 * (M + 2 * L + 4)) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, pow_two]
    have h1 := natAbs_lt_two_pow_of_pos_lt hW_pos hW_lt
    have h2 : Nval.natAbs * Nval.natAbs < 2 ^ (32 * (2 * L + 4)) := by
      calc Nval.natAbs * Nval.natAbs < 2 ^ (32 * (L + 2)) * 2 ^ (32 * (L + 2)) := Nat.mul_lt_mul'' hN_nat hN_nat
        _ = 2 ^ (32 * (2 * L + 4)) := by rw [← Nat.pow_add]; congr 1; ring
    calc W.natAbs * (Nval.natAbs * Nval.natAbs) < 2 ^ (32 * M) * 2 ^ (32 * (2 * L + 4)) := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (32 * (M + 2 * L + 4)) := by
          rw [← Nat.pow_add]; congr 1; ring
  have hn3_le : n3 ≤ M + 2 * L + 4 := by
    apply hreal14.usedLength_le hW0_p trivial (by omega); simp only [cells2, updateMap, ↓reduceIte]; exact hWN_nat
  have hfits3 : max m3 n3 + 1 ≤ (AnyCell.base ⟨.wide, 2⟩).capacity cfg := by
    change max m3 n3 + 1 ≤ Kind.wide.capacity
    have : Kind.wide.capacity = 172720 := rfl
    have h1 : (s + 1) * detLimbBound cfg ≤ 73 * 1345 :=
      Nat.mul_le_mul (by have := ctx.sLe; have := ctx.cfgValid.2.2.2.1; omega) hdet_le
    omega
  obtain ⟨s15, cAdd, hadd, hcAdd⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4380) (by omega)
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
  -- Stage 4 (`4381..4413`): `wide[3] := bkzBudget[0] - wide[2] = bud - newP`, `isNegativeX20`
  obtain ⟨s16, hc15, hpc16, hm15, hr16_18, hr16⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4381) (by omega)
    .x18 (by decide) (by decide) (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0
    (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzBudget, 0⟩ hBud_p) p12 s15 hadd.pc h15_29
  have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide)).trans h15_29
  have h16_30 : s16.getReg .x30 = s0.getReg .x30 := (hr16 .x30 (by decide)).trans h15_30
  obtain ⟨s17, hc16, hpc17, hm16, hr17_19, hr17⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4387) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p13 s16 hpc16 h16_29
  have h17_18 : s17.getReg .x18 = (AnyCell.bkz ⟨.bkzBudget, 0⟩).pointer cfg heap := (hr17 .x18 (by decide)).trans hr16_18
  have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 heap := (hr17 .x29 (by decide)).trans h16_29
  have h17_30 : s17.getReg .x30 = s0.getReg .x30 := (hr17 .x30 (by decide)).trans h16_30
  obtain ⟨s18, hc17, hpc18, hm17, hr18_20, hr18⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4393) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (baseCell_const_lt ⟨.wide, 3⟩ (by change 3 < 4; omega)) p14 s17 hpc17 h17_29
  have h18_18 : s18.getReg .x18 = (AnyCell.bkz ⟨.bkzBudget, 0⟩).pointer cfg heap := (hr18 .x18 (by decide)).trans h17_18
  have h18_19 : s18.getReg .x19 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr18 .x19 (by decide)).trans hr17_19
  have h18_29 : s18.getReg .x29 = BitVec.ofNat 64 heap := (hr18 .x29 (by decide)).trans h17_29
  have h18_30 : s18.getReg .x30 = s0.getReg .x30 := (hr18 .x30 (by decide)).trans h17_30
  have hm15_18 : s18.mem = s15.mem := hm17.trans (hm16.trans hm15)
  have hreal18 := hreal15.of_mem_eq hm15_18
  let m4 := Digit32Cell.usedLength s18 ((AnyCell.bkz ⟨.bkzBudget, 0⟩).pointer cfg heap)
  let n4 := Digit32Cell.usedLength s18 ((AnyCell.base ⟨.wide, 2⟩).pointer cfg heap)
  have hm4_le : m4 ≤ M := by
    apply hreal18.usedLength_le hBud_p hLiveBud hM_pos
    simp only [cells3, cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hBud]
    exact natAbs_lt_two_pow_of_nonneg_lt hbud_nn hbud_lt
  have hnewP_nat : newP.natAbs < 2 ^ (32 * (M + 2 * L + 5)) := by
    have h1 := natAbs_lt_two_pow_of_nonneg_lt hpPrev_nn hpPrev_lt
    have h2 : pPrev.natAbs < 2 ^ (32 * (M + 2 * L + 4)) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : newP.natAbs ≤ pPrev.natAbs + (W * Nval ^ 2).natAbs := Int.natAbs_add_le _ _
    have h4 : 2 * 2 ^ (32 * (M + 2 * L + 4)) ≤ 2 ^ (32 * (M + 2 * L + 5)) := by
      rw [show 32 * (M + 2 * L + 5) = 32 + 32 * (M + 2 * L + 4) by ring, Nat.pow_add]
      exact Nat.mul_le_mul_right _ (by decide)
    omega
  have hn4_le : n4 ≤ M + 2 * L + 5 := by
    apply hreal18.usedLength_le hW2_p trivial (by omega); simp only [cells3, updateMap, ↓reduceIte]; exact hnewP_nat
  have hfits4 : max m4 n4 + 1 ≤ (AnyCell.base ⟨.wide, 3⟩).capacity cfg := by
    change max m4 n4 + 1 ≤ Kind.wide.capacity
    have : Kind.wide.capacity = 172720 := rfl
    have h1 : (s + 1) * detLimbBound cfg ≤ 73 * 1345 :=
      Nat.mul_le_mul (by have := ctx.sLe; have := ctx.cfgValid.2.2.2.1; omega) hdet_le
    omega
  obtain ⟨s19, cSub, hsub, hcSub⟩ := call_add_sub_live (cfg := cfg) (regions := regions) true (caller := 4399) (by omega)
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
  obtain ⟨s20, hc19, hpc20, hm19, hr20_20, hr20⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4400) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (baseCell_const_lt ⟨.wide, 3⟩ (by change 3 < 4; omega)) p16 s19 hsub.pc h19_29
  have h20_29 : s20.getReg .x29 = BitVec.ofNat 64 heap := (hr20 .x29 (by decide)).trans h19_29
  have h20_30 : s20.getReg .x30 = s0.getReg .x30 := (hr20 .x30 (by decide)).trans h19_30
  obtain ⟨s21, hc20, hpc21, hm20, hr21_2, hr21⟩ := ex_isNeg (cfg := cfg) (regions := regions) (start := 4406) (by omega)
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
  have hpre_bound : 180 + mc1 + mc2 + cAdd + cSub + 6 * M ≤ blk09CyclesBoundAt L M := by
    unfold blk09CyclesBoundAt
    have hm1_sq : 14 * m1 * m1 ≤ 14 * (L + 2) * (L + 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm1_le) hm1_le
    have hm2_prod : 14 * m2 * n2 ≤ 14 * (2 * L + 4) * M := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm2_le) hn2_le
      have hcomm : 14 * M * (2 * L + 4) = 14 * (2 * L + 4) * M := by ring
      omega
    omega
  have hbnw4 : BaseNonWideEq cells cells4 :=
    ((BaseNonWideEq.update_wide.trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide
  have hbkz4 : ∀ bc : BkzCell, cells4 (.bkz bc) = cells (.bkz bc) := by
    intro bc; simp only [cells4, cells3, cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]
  -- Case split on `bud < newP`
  by_cases hprune : bud < newP
  · have hne0 : s21.getReg .x2 ≠ s21.getReg .x0 := by rw [h21_2, ite_eq_left hprune, getReg_x0]; decide
    simp only [hne0, ↓reduceIte] at hgs1 hpc22; subst hgs1
    refine ⟨s22, _, _, live, cells4, hcps_pre, by omega, by omega,
      hreal19.of_mem_eq hm19_22, fun _ h => h, hbnw4,
      SlotsBelowEq.of_controlFrame (by omega) hcf_0_22, hcf_0_22 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega),
      h22_29.trans h29.symm, h22_30, ?_⟩
    rw [ite_eq_left hprune]
    exact ⟨hpc22, (hcf_0_22 SLOT_U (by unfold SLOT_U; omega)).trans hU, hbkz4⟩
  · have heq0 : s21.getReg .x2 = s21.getReg .x0 := by rw [h21_2, ite_eq_right hprune, getReg_x0]; rfl
    simp only [heq0, ↓reduceIte] at hgs1 hpc22; subst hgs1
    -- Load `SLOT_U` and test `u = 0`
    obtain ⟨s23, hc22, hpc23, hm22, hr23_21, hr23⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4415) (by omega)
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
      rw [ite_eq_right hprune, ite_eq_left hu0]
      refine ⟨hpc24, (hcf_0_24 SLOT_U (by unfold SLOT_U; omega)).trans (by rw [hU, hu0]), ?_, hbkz4⟩
      have hne : AnyCell.base ⟨.wide, 2⟩ ≠ AnyCell.base ⟨.wide, 3⟩ := by decide
      simp only [cells4, cells3, updateMap, hne, ↓reduceIte, newP, W]
    · have hu_ne0 : s23.getReg .x21 ≠ s23.getReg .x0 := by
        rw [h23_21, getReg_x0]; intro h
        have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.beta_le_256; omega)] at hv; omega
      rw [ite_eq_left hu_ne0] at hgs2 hpc24; subst hgs2
      have h24_21 : s24.getReg .x21 = BitVec.ofNat 64 u := (hr24 .x21).trans h23_21
      -- Copy `wide[2] → bkzPartial[u]`, `SLOT_U := u - 1`, `JAL IDX_ENUM_ENTER`
      obtain ⟨s25, hc24, hpc25, hm24, hr25_18, hr25⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4418) (by omega)
        .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p21 s24 hpc24 h24_29
      have h25_21 : s25.getReg .x21 = BitVec.ofNat 64 u := (hr25 .x21 (by decide)).trans h24_21
      have h25_29 : s25.getReg .x29 = BitVec.ofNat 64 heap := (hr25 .x29 (by decide)).trans h24_29
      have h25_30 : s25.getReg .x30 = s0.getReg .x30 := (hr25 .x30 (by decide)).trans h24_30
      obtain ⟨s26, hc25, hpc26, hm25, hr26_20, hr26⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4424) (by omega)
        .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
        (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg)
        (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzPartial) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzPartial) p22 s25 hpc25 h25_29 h25_21
      have h26_18 : s26.getReg .x18 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr26 .x18 (by decide) (by decide)).trans hr25_18
      have h26_29 : s26.getReg .x29 = BitVec.ofNat 64 heap := (hr26 .x29 (by decide) (by decide)).trans h25_29
      have h26_30 : s26.getReg .x30 = s0.getReg .x30 := (hr26 .x30 (by decide) (by decide)).trans h25_30
      have hm19_26 : s26.mem = s19.mem := hm25.trans (hm24.trans hm19_24)
      have hreal26 := hreal19.of_mem_eq hm19_26
      have hc4_w2 : cells4 (.base ⟨.wide, 2⟩) = newP := by
        have hne : AnyCell.base ⟨.wide, 2⟩ ≠ AnyCell.base ⟨.wide, 3⟩ := by decide
        simp only [cells4, cells3, updateMap, hne, ↓reduceIte]
      let cLen := Digit32Cell.usedLength s26 ((AnyCell.base ⟨.wide, 2⟩).pointer cfg heap)
      have hcLen_le : cLen ≤ M := by
        apply hreal26.usedLength_le hW2_p trivial hM_pos
        rw [hc4_w2]
        have hnewP_nn : 0 ≤ newP := add_nonneg hpPrev_nn (mul_nonneg hW_pos.le (sq_nonneg _))
        exact natAbs_lt_two_pow_of_nonneg_lt hnewP_nn (lt_of_le_of_lt (le_of_not_gt hprune) hbud_lt)
      have hfits_c : cLen ≤ (AnyCell.bkz ⟨.bkzPartial, u⟩).capacity cfg := by
        change cLen ≤ cfg.capP
        have : (s + 1) * detLimbBound cfg ≤ (cfg.beta + 1) * detLimbBound cfg :=
          Nat.mul_le_mul_right _ (by have := ctx.sLe; omega)
        change (cfg.beta + 1) * detLimbBound cfg + 24 ≤ cfg.capP at hcapP
        omega
      obtain ⟨s27, hcopy, _⟩ := call_copy_live (cfg := cfg) (regions := regions) (caller := 4437) (by omega)
        p23.head s26 hpc26 hreal26 ctx.acc (.base ⟨.wide, 2⟩) (.bkz ⟨.bkzPartial, u⟩) hW2_p trivial hPu_p (by intro h; cases h) h26_18 hr26_20 cLen rfl hfits_c
      have h27_29 : s27.getReg .x29 = BitVec.ofNat 64 heap := (hcopy.registers .x29 (Or.inl rfl)).trans h26_29
      have h27_30 : s27.getReg .x30 = s0.getReg .x30 := (hcopy.registers .x30 (Or.inr rfl)).trans h26_30
      have hcf_0_27 : ControlFrame s0 s27 heap := (hcf_0_19.trans (CellControl64.of_memory hm19_26)).trans hcopy.controls
      obtain ⟨s28, hc27, hpc28, hm27, hr28_21, hr28⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4438) (by omega)
        .x21 (by decide) (by unfold SLOT_U; omega) p23.tail.head s27 hcopy.pc h27_29 ctx.acc
      have h28_21 : s28.getReg .x21 = BitVec.ofNat 64 u := hr28_21.trans ((hcf_0_27 SLOT_U (by unfold SLOT_U; omega)).trans hU)
      have h28_29 : s28.getReg .x29 = BitVec.ofNat 64 heap := (hr28 .x29 (by decide)).trans h27_29
      have h28_30 : s28.getReg .x30 = s0.getReg .x30 := (hr28 .x30 (by decide)).trans h27_30
      obtain ⟨s29, hc28, hpc29, hm28, hr29_21, hr29⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4439) (by omega)
        .x21 .x21 (by decide) (-1) p23.tail.tail.head s28 hpc28
      have h29_21 : s29.getReg .x21 = BitVec.ofNat 64 (u - 1) := by
        rw [hr29_21, h28_21]; exact bv_sub_one (by omega) (by have := ctx.sLe; have := ctx.beta_le_256; omega)
      have h29_29 : s29.getReg .x29 = BitVec.ofNat 64 heap := (hr29 .x29 (by decide)).trans h28_29
      have h29_30 : s29.getReg .x30 = s0.getReg .x30 := (hr29 .x30 (by decide)).trans h28_30
      obtain ⟨s30, hc29, hpc30, hreal30, h30_u, h30_slots, hr30⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4440) (by omega)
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
      rw [ite_eq_right hprune, ite_eq_right hu0]
      refine ⟨hpc31, (congrFun hm30 _).trans (h30_u.trans h29_21), Or.inr rfl,
        by simp [cells5, updateMap, newP, W],
        fun bc hne => by
          have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzPartial, u⟩ := fun heq => hne (AnyCell.bkz.inj heq)
          simp only [cells5, updateMap, h, ↓reduceIte]; exact hbkz4 bc⟩

/-! ### Block 10: `blk10_enumNewBest` (`4442..4493`) -/

def blk10CyclesBoundAt (cfg : BkzConfig) (M : Nat) : Nat :=
  30 * (M + 2) + 27 * cfg.beta + 120

theorem blk10_enumNewBest_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (newP : Int)
    (hnewP_pos : 0 < newP)
    (hnewP_lt : newP < (2 : Int) ^ (32 * blockLimbAt cfg pos stop))
    (hnat : HasNativeBase cells sState)
    (hW2 : cells (.base ⟨.wide, 2⟩) = newP)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_NEW_BEST)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal : RealizesLive cfg s0 heap live cells words) :
    ∃ t bs bc words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk10CyclesBoundAt cfg (blockLimbAt cfg pos stop) ∧
      bc ≤ blk10CyclesBoundAt cfg (blockLimbAt cfg pos stop) ∧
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
  have _hβ256 := ctx.beta_le_256
  have hm256 := ctx.maxDim_le_256
  have hs_ge2 := ctx.s_ge_two
  have hcapP := capP_ge hm256
  have hbs := ctx.heap_base_space
  set s := stop - pos
  set M := blockLimbAt cfg pos stop
  have hM_pos : 0 < M := blockLimbAt_pos cfg pos stop
  have hM_le_unif : M ≤ (s + 1) * detLimbBound cfg :=
    blockLimbAt_le_uniform hm256 (by have := ctx.posLt; omega) (by have := ctx.stopLe; have := ctx.kLe; omega)
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4444) (by unfold IDX_ENUM_NEW_BEST; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4450) (by rw [len_loadCellPtrConst])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4456) (by rw [len_loadCellPtrConst])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4462) (by rw [len_loadCellPtrConst])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4465) rfl
  have ⟨pHead, hslices⟩ := hslices.seq_cons_eq (next := 4469) (by rw [len_loopHead])
  have ⟨pB0, hslices⟩ := hslices.seq_cons_eq (next := 4470) rfl
  have ⟨pB1, hslices⟩ := hslices.seq_cons_eq (next := 4478) (by rw [len_loadWordAddrReg])
  have ⟨pB2, hslices⟩ := hslices.seq_cons_eq (next := 4479) rfl
  have ⟨pB3, hslices⟩ := hslices.seq_cons_eq (next := 4487) (by rw [len_loadWordAddrReg])
  have ⟨pB4, hslices⟩ := hslices.seq_cons_eq (next := 4488) rfl
  have ⟨pTail, hslices⟩ := hslices.seq_cons_eq (next := 4492) (by rw [len_loopTail])
  have ⟨pEnd, _⟩ := hslices.seq_cons_eq (next := 4493) rfl
  -- Part A (`4442..4465`): `SLOT_FOUND := 1`, `bkzBudget[0] := wide[2] - 1`, `SLOT_R := 0`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4442) (by omega)
    .x21 .x0 (by decide) 1 p0.head s0 hpc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr1_21, getReg_x0]; decide
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hreal2, h2_fd, h2_slots, hr2⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4443) (by omega)
    .x21 (by unfold SLOT_FOUND; omega) p0.tail.head s1 hpc1 h1_29 (hreal.of_mem_eq hm0) ctx.acc
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30).trans h1_30
  have hW2_p : (AnyCell.base ⟨.wide, 2⟩).placed cfg := by change 2 < 4; omega
  have hC1_p : (AnyCell.base ⟨.constant, 1⟩).placed cfg := by change 1 < 4; omega
  have hBud_p : (AnyCell.bkz ⟨.bkzBudget, 0⟩).placed cfg := by change 0 < 1; omega
  obtain ⟨s3, hc2, hpc3, hm2, hr3_18, hr3⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4444) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p1 s2 hpc2 h2_29
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_19, hr4⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4450) (by omega)
    .x19 (by decide) (by decide) Kind.constant.base Kind.constant.stride 1 (baseCell_const_lt ⟨.constant, 1⟩ (by change 1 < 4; omega)) p2 s3 hpc3 h3_29
  have h4_18 : s4.getReg .x18 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr4 .x18 (by decide)).trans hr3_18
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, hc4, hpc5, hm4, hr5_20, hr5⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4456) (by omega)
    .x20 (by decide) (by decide) (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0
    (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzBudget, 0⟩ hBud_p) p3 s4 hpc4 h4_29
  have h5_18 : s5.getReg .x18 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr5 .x18 (by decide)).trans h4_18
  have h5_19 : s5.getReg .x19 = (AnyCell.base ⟨.constant, 1⟩).pointer cfg heap := (hr5 .x19 (by decide)).trans hr4_19
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  have hm25 : s5.mem = s2.mem := hm4.trans (hm3.trans hm2)
  have hreal5 := hreal2.of_mem_eq hm25
  let m1 := Digit32Cell.usedLength s5 ((AnyCell.base ⟨.wide, 2⟩).pointer cfg heap)
  let n1 := Digit32Cell.usedLength s5 ((AnyCell.base ⟨.constant, 1⟩).pointer cfg heap)
  have hm1_le : m1 ≤ M := by
    apply hreal5.usedLength_le hW2_p trivial hM_pos
    rw [hW2]; exact natAbs_lt_two_pow_of_pos_lt hnewP_pos hnewP_lt
  have hn1_le : n1 ≤ 1 := (hreal5.cellValid (.base ⟨.constant, 1⟩) hC1_p trivial).1.fits
  have hfits : max m1 n1 + 1 ≤ (AnyCell.bkz ⟨.bkzBudget, 0⟩).capacity cfg := by
    change max m1 n1 + 1 ≤ cfg.capP
    have : (s + 1) * detLimbBound cfg ≤ (cfg.beta + 1) * detLimbBound cfg :=
      Nat.mul_le_mul_right _ (by have := ctx.sLe; omega)
    change (cfg.beta + 1) * detLimbBound cfg + 24 ≤ cfg.capP at hcapP; omega
  obtain ⟨s6, cSub, hsub, hcSub⟩ := call_add_sub_live (cfg := cfg) (regions := regions) true (caller := 4462) (by omega)
    p4.head s5 hpc5 hreal5 ctx.acc (.base ⟨.wide, 2⟩) (.base ⟨.constant, 1⟩) (.bkz ⟨.bkzBudget, 0⟩)
    hW2_p trivial hC1_p trivial hBud_p (by decide) (by decide) h5_18 h5_19 hr5_20 m1 n1 rfl rfl hfits
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hsub.registers .x29 (Or.inl rfl)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hsub.registers .x30 (Or.inr rfl)).trans h5_30
  let live1 := addLive live (.bkz ⟨.bkzBudget, 0⟩)
  let cells1 := updateMap cells (.bkz ⟨.bkzBudget, 0⟩) (newP - 1)
  have hreal6 : RealizesLive cfg s6 heap live1 cells1 words := by
    have heq : cells (.base ⟨.wide, 2⟩) - cells (.base ⟨.constant, 1⟩) = newP - 1 := by rw [hW2, hnat.2]
    simpa only [live1, cells1, heq, ↓reduceIte] using hsub.realizes
  obtain ⟨s7, hc6, hpc7, hm6, hr7_21, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4463) (by omega)
    .x21 .x0 (by decide) 0 p4.tail.head s6 hsub.pc
  have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 0 := by rw [hr7_21, getReg_x0]; decide
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨s8, hc7, hpc8, hreal8, h8_r, h8_slots, hr8⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4464) (by omega)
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
  -- Part B (`4465..4492`): loop `r = 0 .. s`: `bkzBestZ[r] := bkzZ[r]`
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
    (by unfold SLOT_R; omega) (by unfold SLOT_S; omega) (by have := ctx.sLe; have := ctx.beta_le_256; omega)
    pHead pTail ctx.acc Inv
    (fun r st _ ⟨_, hpc', h29', _, hR', hS', _, _, _, _, _, _, _⟩ => ⟨hpc', h29', hR', hS'⟩)
    (fun r st hr ⟨words_r, _, _, h30', hR', hS', hFd', hU', hTop', hreal_r, hbz_r, hoth_r, hsl_r⟩
      sB hBpc hBmem hB29 hB30 _ _ => by
      obtain ⟨sb0, hcb0, hpcb0, hmb0, hrb0_21, hrb0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4469) (by omega)
        .x21 (by decide) (by unfold SLOT_R; omega) pB0.head sB hBpc hB29 ctx.acc
      have hb0_21 : sb0.getReg .x21 = BitVec.ofNat 64 r := hrb0_21.trans ((congrFun hBmem _).trans hR')
      have hb0_29 : sb0.getReg .x29 = BitVec.ofNat 64 heap := (hrb0 .x29 (by decide)).trans hB29
      have hb0_30 : sb0.getReg .x30 = s0.getReg .x30 := (hrb0 .x30 (by decide)).trans (hB30.trans h30')
      obtain ⟨sb1, hcb1, hpcb1, hmb1, hrb1_18, hrb1⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4470) (by omega)
        .x18 .x21 (by decide) (by decide) (by decide) (by decide)
        (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzZ) (by have := ctx.sLe; have := ctx.beta_le_256; omega) pB1 sb0 hpcb0 hb0_29 hb0_21
      have hb1_21 : sb1.getReg .x21 = BitVec.ofNat 64 r := (hrb1 .x21 (by decide) (by decide)).trans hb0_21
      have hb1_29 : sb1.getReg .x29 = BitVec.ofNat 64 heap := (hrb1 .x29 (by decide) (by decide)).trans hb0_29
      have hb1_30 : sb1.getReg .x30 = s0.getReg .x30 := (hrb1 .x30 (by decide) (by decide)).trans hb0_30
      have hZr_p : (BkzWord.mk .bkzZ r).placed cfg := by change r < cfg.beta; have := ctx.sLe; omega
      obtain ⟨sb2, hcb2, hpcb2, hmb2, hrb2_22, hrb2⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4478) (by omega)
        .x22 .x18 (by decide) pB2.head sb1 hpcb1 (((hreal_r.of_mem_eq hBmem).of_mem_eq hmb0).of_mem_eq hmb1) ctx.acc ⟨.bkzZ, r⟩ hZr_p hrb1_18
      have hb2_22 : sb2.getReg .x22 = words ⟨.bkzZ, r⟩ := hrb2_22.trans (hoth_r ⟨.bkzZ, r⟩ (by intro h; cases h))
      have hb2_21 : sb2.getReg .x21 = BitVec.ofNat 64 r := (hrb2 .x21 (by decide)).trans hb1_21
      have hb2_29 : sb2.getReg .x29 = BitVec.ofNat 64 heap := (hrb2 .x29 (by decide)).trans hb1_29
      have hb2_30 : sb2.getReg .x30 = s0.getReg .x30 := (hrb2 .x30 (by decide)).trans hb1_30
      obtain ⟨sb3, hcb3, hpcb3, hmb3, hrb3_20, hrb3⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4479) (by omega)
        .x20 .x21 (by decide) (by decide) (by decide) (by decide)
        (BkzWordKind.bkzBestZ.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzBestZ) (by have := ctx.sLe; have := ctx.beta_le_256; omega) pB3 sb2 hpcb2 hb2_29 hb2_21
      have hb3_22 : sb3.getReg .x22 = words ⟨.bkzZ, r⟩ := (hrb3 .x22 (by decide) (by decide)).trans hb2_22
      have hb3_29 : sb3.getReg .x29 = BitVec.ofNat 64 heap := (hrb3 .x29 (by decide) (by decide)).trans hb2_29
      have hb3_30 : sb3.getReg .x30 = s0.getReg .x30 := (hrb3 .x30 (by decide) (by decide)).trans hb2_30
      have hBZr_p : (BkzWord.mk .bkzBestZ r).placed cfg := by change r < cfg.beta; have := ctx.sLe; omega
      have hmb_03 : sb3.mem = sB.mem := hmb3.trans (hmb2.trans (hmb1.trans hmb0))
      obtain ⟨sb4, hcb4, hpcb4, hreal_b4, hcf_b4, hrb4⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4487) (by omega)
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
  have hbound : 22 + cSub + ((s - 0) * (19 + 7) + 4) + 1 ≤ blk10CyclesBoundAt cfg M := by
    unfold blk10CyclesBoundAt
    have h2 : (s - 0) * 26 ≤ cfg.beta * 26 := by rw [Nat.sub_zero]; exact Nat.mul_le_mul_right 26 ctx.sLe
    omega
  refine ⟨sFin, _, _, wordsF, hcps_all, by omega, by omega, hpcFin,
    (hrealF.of_mem_eq hsEnd_mem).of_mem_eq hmFin, hbzF, hothF,
    (congrFun hmFin _).trans ((congrFun hsEnd_mem _).trans hLEFd),
    (congrFun hmFin _).trans ((congrFun hsEnd_mem _).trans hLEU),
    (congrFun hmFin _).trans ((congrFun hsEnd_mem _).trans hLETop),
    (hslF.trans (SlotsBelowEq.of_mem_eq hsEnd_mem)).trans (SlotsBelowEq.of_mem_eq hmFin),
    ((hrFin .x29).trans (hsEnd_29.trans hLE29)).trans h29.symm,
    (hrFin .x30).trans (hsEnd_30.trans hLE30)⟩

/-! ### Block 11: `blk11_enumPrune` (`4493..4500`) -/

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
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4495) (by unfold IDX_ENUM_PRUNE; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4497) (by rw [len_gateNe])
  have ⟨p2, _⟩ := hslices.seq_cons_eq (next := 4500) rfl
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4493) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4494) (by omega)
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
    obtain ⟨s4, hc3, hpc4, hm3, hr4_23, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4498) (by omega)
      .x23 (by decide) (by unfold SLOT_S; omega) p2.tail.head s3 hpc3 h3_29 ctx.acc
    have h4_23 : s4.getReg .x23 = BitVec.ofNat 64 (stop - pos) := hr4_23.trans ((congrFun hm03 _).trans hS)
    have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
    have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
    obtain ⟨s5, hc4, hpc5, hreal5, h5_top, h5_slots, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4499) (by omega)
      .x23 (by unfold SLOT_TOP_NZ; omega) p2.tail.tail.head s4 hpc4 h4_29 ((hreal.of_mem_eq hm03).of_mem_eq hm3) ctx.acc
    refine ⟨s5, 6, (((hc0.trans hc1).trans hc2).trans hc3).trans hc4, by omega, hpc5, hreal5,
      by rw [ite_eq_left heq]; exact h5_top.trans h4_23,
      (SlotsBelowEq.of_mem_eq (hm3.trans hm03)).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOP_NZ; omega) h5_slots),
      ((hr5 .x29).trans h4_29).trans h29.symm, (hr5 .x30).trans h4_30⟩
  · have hreg_ne : s2.getReg .x21 ≠ s2.getReg .x22 := by
      rw [h2_21, h2_22]; intro h
      have hv := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact heq hv
    rw [ite_eq_left hreg_ne] at hgs hpc3; subst hgs
    obtain ⟨s4, hc3, hpc4, hm3, hr4⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_ENUM_BACKTRACK; omega) p2.head s3 hpc3
    refine ⟨s4, 4, ((hc0.trans hc1).trans hc2).trans hc3, by omega, hpc4,
      (hreal.of_mem_eq hm03).of_mem_eq hm3,
      by rw [ite_eq_right heq]; exact (congrFun (hm3.trans hm03) _).trans hTop,
      SlotsBelowEq.of_mem_eq (hm3.trans hm03),
      ((hr4 .x29).trans h3_29).trans h29.symm, (hr4 .x30).trans h3_30⟩

/-! ### Block 12: `blk12_enumBacktrack` (`4500..4517`) -/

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
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4504) (by unfold IDX_ENUM_BACKTRACK; rfl)
  have ⟨p1, _⟩ := hslices.seq_cons_eq (next := 4506) (by rw [len_gateLtu])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4500) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 (s - 1) := hr1_21.trans hU
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4501) (by omega)
    .x21 .x21 (by decide) 1 p0.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 s := by
    rw [hr2_21, h1_21, bv_add_one, show s - 1 + 1 = s by omega]
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hreal3, _, h3_slots, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4502) (by omega)
    .x21 (by unfold SLOT_U; omega) p0.tail.tail.head s2 hpc2 h2_29 ((hreal.of_mem_eq hm0).of_mem_eq hm1) ctx.acc
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 s := (hr3 .x21).trans h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4503) (by omega)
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
  have _hβ256 := ctx.beta_le_256
  let s := stop - pos
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4504) (by unfold IDX_ENUM_BACKTRACK; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4506) (by rw [len_gateLtu])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4514) (by rw [len_loadWordAddrReg])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4515) rfl
  have ⟨p4, _⟩ := hslices.seq_cons_eq (next := 4517) (by rw [len_gateEq])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4500) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 u := hr1_21.trans hU
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4501) (by omega)
    .x21 .x21 (by decide) 1 p0.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 (u + 1) := by rw [hr2_21, h1_21]; exact bv_add_one
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hreal3, h3_u, h3_slots, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4502) (by omega)
    .x21 (by unfold SLOT_U; omega) p0.tail.tail.head s2 hpc2 h2_29 ((hreal.of_mem_eq hm0).of_mem_eq hm1) ctx.acc
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (u + 1) := (hr3 .x21).trans h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4503) (by omega)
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
      Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.beta_le_256; omega),
      Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.beta_le_256; omega)]; exact hu1s
  simp only [hlt, ↓reduceIte] at hgs1 hpc5; subst hgs1
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 (u + 1) := (hr5 .x21).trans h4_21
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_20, hr6⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4506) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzMode.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzMode) (by have := ctx.sLe; have := ctx.beta_le_256; omega) p2 s5 hpc5 h5_29 h5_21
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide) (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide) (by decide)).trans h5_30
  have hM_p : (BkzWord.mk .bkzMode (u + 1)).placed cfg := by change u + 1 < cfg.beta; have := ctx.sLe; omega
  have hm36 : s6.mem = s3.mem := hm5.trans (hm4.trans hm3)
  obtain ⟨s7, hc6, hpc7, hm6, hr7_23, hr7⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4514) (by omega)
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

/-! ### Block 13: `blk13_enumAdvSym` (`4517..4575`) -/

def blk13CyclesBoundAt (L : Nat) : Nat :=
  40 * L + 200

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
      bs ≤ blk13CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) ∧
      bc ≤ blk13CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) ∧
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
  have _hβ256 := ctx.beta_le_256
  have hm256 := ctx.maxDim_le_256
  set L := detLimbAt cfg.maxDim (pos + u + 1)
  have hL_pos : 0 < L := detLimbAt_pos cfg.maxDim (pos + u + 1)
  have hL_le : L ≤ 1345 :=
    (detLimbAt_le_bound hm256 (by have := ctx.stopLe; have := ctx.kLe; omega)).trans
      (detLimbBound_le_1345 hm256)
  let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4519) (by unfold IDX_ENUM_ADV_SYM; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4527) (by rw [len_loadWordAddrReg])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4530) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4544) (by rw [len_int64ToSmall])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4550) (by rw [len_loadCellPtrConst])
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 4554) rfl
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 4567) (by rw [len_loadCellPtrReg])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 4573) (by rw [len_loadCellPtrConst])
  have ⟨p8, _⟩ := hslices.seq_cons_eq (next := 4575) rfl
  -- `SLOT_TOP_NZ := u`, `bkzZ[u] := zCur + 1`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4517) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 u := hr1_21.trans hU
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hreal2, h2_top, h2_slots, hr2⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4518) (by omega)
    .x21 (by unfold SLOT_TOP_NZ; omega) p0.tail.head s1 hpc1 h1_29 (hreal.of_mem_eq hm0) ctx.acc
  have h2_top' : s2.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 u := h2_top.trans h1_21
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 u := (hr2 .x21).trans h1_21
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30).trans h1_30
  have hsl_02 : SlotsBelowEq heap 56 s0 s2 :=
    (SlotsBelowEq.of_mem_eq hm0).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOP_NZ; omega) h2_slots)
  obtain ⟨s3, hc2, hpc3, hm2, hr3_20, hr3⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4519) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzZ) (by have := ctx.sLe; have := ctx.beta_le_256; omega) p1 s2 hpc2 h2_29 h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide) (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide) (by decide)).trans h2_30
  have hZu_p : (BkzWord.mk .bkzZ u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4527) (by omega)
    .x22 .x20 (by decide) p2.head s3 hpc3 (hreal2.of_mem_eq hm2) ctx.acc ⟨.bkzZ, u⟩ hZu_p hr3_20
  have h4_22 : s4.getReg .x22 = BitVec.ofInt 64 zCur := hr4_22.trans hZu
  have h4_20 : s4.getReg .x20 = (BkzWord.mk .bkzZ u).address cfg heap := (hr4 .x20 (by decide)).trans hr3_20
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, hc4, hpc5, hm4, hr5_22, hr5⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4528) (by omega)
    .x22 .x22 (by decide) 1 p2.tail.head s4 hpc4
  have h5_22 : s5.getReg .x22 = BitVec.ofInt 64 (zCur + 1) := by rw [hr5_22, h4_22]; exact bv_ofInt_add_one zCur
  have h5_20 : s5.getReg .x20 = (BkzWord.mk .bkzZ u).address cfg heap := (hr5 .x20 (by decide)).trans h4_20
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  have hm25 : s5.mem = s2.mem := hm4.trans (hm3.trans hm2)
  obtain ⟨s6, hc5, hpc6, hreal6, hcf6, hr6⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4529) (by omega)
    .x20 .x22 p2.tail.tail.head s5 hpc5 (hreal2.of_mem_eq hm25) ctx.acc ⟨.bkzZ, u⟩ hZu_p h5_20
  have h6_22 : s6.getReg .x22 = BitVec.ofInt 64 (zCur + 1) := (hr6 .x22).trans h5_22
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30).trans h5_30
  let words1 := updateMap words ⟨.bkzZ, u⟩ (BitVec.ofInt 64 (zCur + 1))
  have hreal6' : RealizesLive cfg s6 heap live cells words1 := by simpa only [words1, h5_22] using hreal6
  -- `int64ToSmall cfg .x22 0 4530`
  have hSm0_p : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
  obtain ⟨s7, hc6, hpc7, hreal7, hcf7, h7_29', h7_30'⟩ := int64ToSmall_live (cfg := cfg) (regions := regions)
    (cur := 4530) (smallIdx := 0) (by omega) .x22 (by decide) (by omega)
    (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzScalarTmp) (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzSmall, 0⟩ hSm0_p)
    p3 s6 hpc6 h6_29 hreal6' ctx.acc
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := h7_29'.trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := h7_30'.trans h6_30
  let live1 := addLive live (.bkz ⟨.bkzSmall, 0⟩)
  let cells1 := updateMap cells (.bkz ⟨.bkzSmall, 0⟩) (zCur + 1)
  let words2 := updateMap words1 ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (zCur + 1))
  have hreal7' : RealizesLive cfg s7 heap live1 cells1 words2 := by
    have ht : (s6.getReg .x22).toInt = zCur + 1 := by rw [h6_22]; exact bv_ofInt_toInt_small hz_small
    rw [ht, h6_22] at hreal7
    exact hreal7
  have hcf_27 : ControlFrame s2 s7 heap := ((CellControl64.of_memory hm25).trans hcf6).trans hcf7
  -- `wide[1] := bkzSmall[0] * det[pos + u + 1]`; `JAL IDX_ENUM_TEST_N`
  obtain ⟨s8, hc7, hpc8, hm7, hr8_18, hr8⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4544) (by omega)
    .x18 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
    (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzSmall, 0⟩ hSm0_p) p4 s7 hpc7 h7_29
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  obtain ⟨s9, hc8, hpc9, hm8, hr9_21, hr9⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4550) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p5.head s8 hpc8 h8_29 ctx.acc
  have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 pos :=
    hr9_21.trans ((congrFun hm7 _).trans ((hcf_27 SLOT_POS (by unfold SLOT_POS; omega)).trans ((hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos)))
  have h9_18 : s9.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr9 .x18 (by decide)).trans hr8_18
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hr9 .x29 (by decide)).trans h8_29
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 := (hr9 .x30 (by decide)).trans h8_30
  obtain ⟨s10, hc9, hpc10, hm9, hr10_22, hr10⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4551) (by omega)
    .x22 (by decide) (by unfold SLOT_U; omega) p5.tail.head s9 hpc9 h9_29 ctx.acc
  have h10_22 : s10.getReg .x22 = BitVec.ofNat 64 u :=
    hr10_22.trans ((congrFun (hm8.trans hm7) _).trans ((hcf_27 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl_02 SLOT_U (by unfold SLOT_U; omega)).trans hU)))
  have h10_18 : s10.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr10 .x18 (by decide)).trans h9_18
  have h10_21 : s10.getReg .x21 = BitVec.ofNat 64 pos := (hr10 .x21 (by decide)).trans h9_21
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_21, hr11⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4552) (by omega)
    .x21 .x21 .x22 (by decide) p5.tail.tail.head s10 hpc10
  have h11_21 : s11.getReg .x21 = BitVec.ofNat 64 (pos + u) := by rw [hr11_21, h10_21, h10_22]; exact bv_add_nat
  have h11_18 : s11.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr11 .x18 (by decide)).trans h10_18
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  obtain ⟨s12, hc11, hpc12, hm11, hr12_21, hr12⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4553) (by omega)
    .x21 .x21 (by decide) 1 p5.tail.tail.tail.head s11 hpc11
  have h12_21 : s12.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := by rw [hr12_21, h11_21]; exact bv_add_one
  have h12_18 : s12.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr12 .x18 (by decide)).trans h11_18
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide)).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hr12 .x30 (by decide)).trans h11_30
  obtain ⟨s13, hc12, hpc13, hm12, hr13_19, hr13⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4554) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p6 s12 hpc12 h12_29 h12_21
  have h13_18 : s13.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr13 .x18 (by decide) (by decide)).trans h12_18
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide) (by decide)).trans h12_29
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 := (hr13 .x30 (by decide) (by decide)).trans h12_30
  obtain ⟨s14, hc13, hpc14, hm13, hr14_20, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4567) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p7 s13 hpc13 h13_29
  have h14_18 : s14.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr14 .x18 (by decide)).trans h13_18
  have h14_19 : s14.getReg .x19 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr14 .x19 (by decide)).trans hr13_19
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29 (by decide)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hr14 .x30 (by decide)).trans h13_30
  have hm7_14 : s14.mem = s7.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))))
  have hreal14 := hreal7'.of_mem_eq hm7_14
  have hD_p : (AnyCell.base ⟨.determinant, pos + u + 1⟩).placed cfg := by change pos + u + 1 < 257; have := ctx.stopLe; have := ctx.kLe; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  have hnat1 : HasNativeBase cells1 sState := hnat.of_nonWideEq BaseNonWideEq.update_bkz
  let m1 := Digit32Cell.usedLength s14 ((AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap)
  let n1 := Digit32Cell.usedLength s14 ((AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap)
  have hm1_le : m1 ≤ 2 := (hreal14.cellValid (.bkz ⟨.bkzSmall, 0⟩) hSm0_p (Or.inr rfl)).1.fits
  have hn1_le : n1 ≤ L := by
    apply hreal14.usedLength_le hD_p trivial hL_pos
    rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]
    exact det_natAbs_lt_limbAt hm256 ctx.kLe ctx.boundary ctx.detPow ⟨pos + u + 1, by have := ctx.stopLe; omega⟩
  obtain ⟨s15, ms1, mc1, hmul, hms1, hmc1⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4573) (by omega)
    p8.head s14 hpc14 hreal14 ctx.acc (.bkz ⟨.bkzSmall, 0⟩) (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 1⟩)
    hSm0_p (Or.inr rfl) hD_p trivial hW1_p (by intro h; cases h) (by intro h; cases h) h14_18 h14_19 hr14_20 m1 n1 rfl rfl (by change m1 + n1 ≤ 172720; omega)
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
    by unfold blk13CyclesBoundAt; omega, by unfold blk13CyclesBoundAt; omega, hpc16,
    ?_, fun _ h => Or.inl h, BaseNonWideEq.update_bkz.trans BaseNonWideEq.update_wide,
    by simp [cells2, updateMap, D],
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

/-! ### Block 14: `blk14_enumAdvZigzag` (`4575..4673`) -/

def blk14CyclesBoundAt (L : Nat) : Nat :=
  68 * L + 400

theorem blk14_enumAdvZigzag_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (zCur stepCur C : Int)
    (hstep_small : |stepCur| < (2 : Int) ^ 60)
    (hzNext_small : |zCur + stepCur| < (2 : Int) ^ 60)
    (hC_nat : C.natAbs < 2 ^ (32 * (detLimbAt cfg.maxDim (pos + u + 1) + 2)))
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
      bs ≤ blk14CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) ∧
      bc ≤ blk14CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) ∧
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
  have _hβ256 := ctx.beta_le_256
  have hm256 := ctx.maxDim_le_256
  set L := detLimbAt cfg.maxDim (pos + u + 1)
  have hL_pos : 0 < L := detLimbAt_pos cfg.maxDim (pos + u + 1)
  have hL_le : L ≤ 1345 :=
    (detLimbAt_le_bound hm256 (by have := ctx.stopLe; have := ctx.kLe; omega)).trans
      (detLimbBound_le_1345 hm256)
  let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4576) (by unfold IDX_ENUM_ADV_ZIGZAG; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4584) (by rw [len_loadWordAddrReg])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4585) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4593) (by rw [len_loadWordAddrReg])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4601) rfl
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 4615) (by rw [len_int64ToSmall])
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 4621) (by rw [len_loadCellPtrConst])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 4625) rfl
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 4638) (by rw [len_loadCellPtrReg])
  have ⟨p9, hslices⟩ := hslices.seq_cons_eq (next := 4644) (by rw [len_loadCellPtrConst])
  have ⟨p10, hslices⟩ := hslices.seq_cons_eq (next := 4645) rfl
  have ⟨p11, hslices⟩ := hslices.seq_cons_eq (next := 4651) (by rw [len_loadCellPtrConst])
  have ⟨p12, hslices⟩ := hslices.seq_cons_eq (next := 4652) rfl
  have ⟨p13, hslices⟩ := hslices.seq_cons_eq (next := 4665) (by rw [len_loadCellPtrReg])
  have ⟨p14, hslices⟩ := hslices.seq_cons_eq (next := 4671) (by rw [len_loadCellPtrConst])
  have ⟨p15, _⟩ := hslices.seq_cons_eq (next := 4673) rfl
  have hZu_p : (BkzWord.mk .bkzZ u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hSt_p : (BkzWord.mk .bkzStep u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hSm0_p : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
  have hCu_p : (AnyCell.bkz ⟨.bkzC, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hD_p : (AnyCell.base ⟨.determinant, pos + u + 1⟩).placed cfg := by change pos + u + 1 < 257; have := ctx.stopLe; have := ctx.kLe; omega
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  -- Stage 1 (`4575..4601`): update `bkzZ[u]` and `bkzStep[u]`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4575) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 u := hr1_21.trans hU
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_18, hr2⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4576) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzZ) (by have := ctx.sLe; have := ctx.beta_le_256; omega) p1 s1 hpc1 h1_29 h1_21
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 u := (hr2 .x21 (by decide) (by decide)).trans h1_21
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide) (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide) (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4584) (by omega)
    .x22 .x18 (by decide) p2.head s2 hpc2 ((hreal.of_mem_eq hm0).of_mem_eq hm1) ctx.acc ⟨.bkzZ, u⟩ hZu_p hr2_18
  have h3_22 : s3.getReg .x22 = BitVec.ofInt 64 zCur := hr3_22.trans hZu
  have h3_18 : s3.getReg .x18 = (BkzWord.mk .bkzZ u).address cfg heap := (hr3 .x18 (by decide)).trans hr2_18
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 u := (hr3 .x21 (by decide)).trans h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_19, hr4⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4585) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzStep.base cfg) (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzStep) (by have := ctx.sLe; have := ctx.beta_le_256; omega) p3 s3 hpc3 h3_29 h3_21
  have h4_18 : s4.getReg .x18 = (BkzWord.mk .bkzZ u).address cfg heap := (hr4 .x18 (by decide) (by decide)).trans h3_18
  have h4_22 : s4.getReg .x22 = BitVec.ofInt 64 zCur := (hr4 .x22 (by decide) (by decide)).trans h3_22
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide) (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide) (by decide)).trans h3_30
  have hm04 : s4.mem = s0.mem := hm3.trans (hm2.trans (hm1.trans hm0))
  obtain ⟨s5, hc4, hpc5, hm4, hr5_23, hr5⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4593) (by omega)
    .x23 .x19 (by decide) p4.head s4 hpc4 (hreal.of_mem_eq hm04) ctx.acc ⟨.bkzStep, u⟩ hSt_p hr4_19
  have h5_23 : s5.getReg .x23 = BitVec.ofInt 64 stepCur := hr5_23.trans hStu
  have h5_18 : s5.getReg .x18 = (BkzWord.mk .bkzZ u).address cfg heap := (hr5 .x18 (by decide)).trans h4_18
  have h5_19 : s5.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr5 .x19 (by decide)).trans hr4_19
  have h5_22 : s5.getReg .x22 = BitVec.ofInt 64 zCur := (hr5 .x22 (by decide)).trans h4_22
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_22, hr6⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4594) (by omega)
    .x22 .x22 .x23 (by decide) p4.tail.head s5 hpc5
  have h6_22 : s6.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := by rw [hr6_22, h5_22, h5_23]; exact bv_ofInt_add zCur stepCur
  have h6_18 : s6.getReg .x18 = (BkzWord.mk .bkzZ u).address cfg heap := (hr6 .x18 (by decide)).trans h5_18
  have h6_19 : s6.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr6 .x19 (by decide)).trans h5_19
  have h6_23 : s6.getReg .x23 = BitVec.ofInt 64 stepCur := (hr6 .x23 (by decide)).trans h5_23
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide)).trans h5_30
  have hm06 : s6.mem = s0.mem := hm5.trans (hm4.trans hm04)
  obtain ⟨s7, hc6, hpc7, hreal7, hcf7, hr7⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4595) (by omega)
    .x18 .x22 p4.tail.tail.head s6 hpc6 (hreal.of_mem_eq hm06) ctx.acc ⟨.bkzZ, u⟩ hZu_p h6_18
  have h7_19 : s7.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr7 .x19).trans h6_19
  have h7_22 : s7.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr7 .x22).trans h6_22
  have h7_23 : s7.getReg .x23 = BitVec.ofInt 64 stepCur := (hr7 .x23).trans h6_23
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30).trans h6_30
  let words1 := updateMap words ⟨.bkzZ, u⟩ (BitVec.ofInt 64 (zCur + stepCur))
  have hreal7' : RealizesLive cfg s7 heap live cells words1 := by simpa only [words1, h6_22] using hreal7
  -- `stepNext`: SRLI x4, x23, 63; ADD x4, x4, x4; ADDI x4, x4, -1; SUB x23, x4, x23; SD x19, x23, 0
  obtain ⟨s8, hc7, hpc8, hm7, hr8_4, hr8⟩ := ex_srli (whole := bkzImage cfg) (regions := regions) (idx := 4596) (by omega)
    .x4 .x23 (by decide) 63#6 p4.tail.tail.tail.head s7 hpc7
  have h8_19 : s8.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr8 .x19 (by decide)).trans h7_19
  have h8_22 : s8.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr8 .x22 (by decide)).trans h7_22
  have h8_23 : s8.getReg .x23 = BitVec.ofInt 64 stepCur := (hr8 .x23 (by decide)).trans h7_23
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  obtain ⟨s9, hc8, hpc9, hm8, hr9_4, hr9⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4597) (by omega)
    .x4 .x4 .x4 (by decide) p4.tail.tail.tail.tail.head s8 hpc8
  have h9_19 : s9.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr9 .x19 (by decide)).trans h8_19
  have h9_22 : s9.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr9 .x22 (by decide)).trans h8_22
  have h9_23 : s9.getReg .x23 = BitVec.ofInt 64 stepCur := (hr9 .x23 (by decide)).trans h8_23
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hr9 .x29 (by decide)).trans h8_29
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 := (hr9 .x30 (by decide)).trans h8_30
  obtain ⟨s10, hc9, hpc10, hm9, hr10_4, hr10⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4598) (by omega)
    .x4 .x4 (by decide) (-1) p4.tail.tail.tail.tail.tail.head s9 hpc9
  have h10_19 : s10.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr10 .x19 (by decide)).trans h9_19
  have h10_22 : s10.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr10 .x22 (by decide)).trans h9_22
  have h10_23 : s10.getReg .x23 = BitVec.ofInt 64 stepCur := (hr10 .x23 (by decide)).trans h9_23
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_23, hr11⟩ := ex_sub (whole := bkzImage cfg) (regions := regions) (idx := 4599) (by omega)
    .x23 .x4 .x23 (by decide) p4.tail.tail.tail.tail.tail.tail.head s10 hpc10
  have h11_23 : s11.getReg .x23 = BitVec.ofInt 64 (stepNext stepCur) := by
    rw [hr11_23, hr10_4, hr9_4, hr8_4, h7_23, h10_23]
    exact bv_step_update hstep_small
  have h11_19 : s11.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr11 .x19 (by decide)).trans h10_19
  have h11_22 : s11.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr11 .x22 (by decide)).trans h10_22
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  have hm7_11 : s11.mem = s7.mem := hm10.trans (hm9.trans (hm8.trans hm7))
  obtain ⟨s12, hc11, hpc12, hreal12, hcf12, hr12⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4600) (by omega)
    .x19 .x23 p4.tail.tail.tail.tail.tail.tail.tail.head s11 hpc11 (hreal7'.of_mem_eq hm7_11) ctx.acc ⟨.bkzStep, u⟩ hSt_p h11_19
  have h12_22 : s12.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr12 .x22).trans h11_22
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hr12 .x30).trans h11_30
  let words2 := updateMap words1 ⟨.bkzStep, u⟩ (BitVec.ofInt 64 (stepNext stepCur))
  have hreal12' : RealizesLive cfg s12 heap live cells words2 := by simpa only [words2, h11_23] using hreal12
  -- Stage 2 (`4601..4645`): `int64ToSmall`, `wide[0] := bkzSmall[0] * det[pos+u+1]`
  obtain ⟨s13, hc12, hpc13, hreal13, hcf13, h13_29', h13_30'⟩ := int64ToSmall_live (cfg := cfg) (regions := regions)
    (cur := 4601) (smallIdx := 0) (by omega) .x22 (by decide) (by omega)
    (bkzRegion_base_lt_bare cfg ctx.cfgValid .bkzScalarTmp) (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzSmall, 0⟩ hSm0_p)
    p5 s12 hpc12 h12_29 hreal12' ctx.acc
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := h13_29'.trans h12_29
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 := h13_30'.trans h12_30
  let live1 := addLive live (.bkz ⟨.bkzSmall, 0⟩)
  let cells1 := updateMap cells (.bkz ⟨.bkzSmall, 0⟩) (zCur + stepCur)
  let words3 := updateMap words2 ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (zCur + stepCur))
  have hreal13' : RealizesLive cfg s13 heap live1 cells1 words3 := by
    have ht : (s12.getReg .x22).toInt = zCur + stepCur := by rw [h12_22]; exact bv_ofInt_toInt_small hzNext_small
    rw [ht, h12_22] at hreal13
    exact hreal13
  have hcf_0_13 : ControlFrame s0 s13 heap :=
    ((((CellControl64.of_memory hm06).trans hcf7).trans (CellControl64.of_memory hm7_11)).trans hcf12).trans hcf13
  obtain ⟨s14, hc13, hpc14, hm13, hr14_18, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4615) (by omega)
    .x18 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
    (bkzCell_const_lt cfg ctx.cfgValid ⟨.bkzSmall, 0⟩ hSm0_p) p6 s13 hpc13 h13_29
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29 (by decide)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hr14 .x30 (by decide)).trans h13_30
  obtain ⟨s15, hc14, hpc15, hm14, hr15_21, hr15⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4621) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p7.head s14 hpc14 h14_29 ctx.acc
  have h15_21 : s15.getReg .x21 = BitVec.ofNat 64 pos := hr15_21.trans ((congrFun hm13 _).trans ((hcf_0_13 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos))
  have h15_18 : s15.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr15 .x18 (by decide)).trans hr14_18
  have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (hr15 .x29 (by decide)).trans h14_29
  have h15_30 : s15.getReg .x30 = s0.getReg .x30 := (hr15 .x30 (by decide)).trans h14_30
  obtain ⟨s16, hc15, hpc16, hm15, hr16_22, hr16⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4622) (by omega)
    .x22 (by decide) (by unfold SLOT_U; omega) p7.tail.head s15 hpc15 h15_29 ctx.acc
  have h16_22 : s16.getReg .x22 = BitVec.ofNat 64 u := hr16_22.trans ((congrFun (hm14.trans hm13) _).trans ((hcf_0_13 SLOT_U (by unfold SLOT_U; omega)).trans hU))
  have h16_18 : s16.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr16 .x18 (by decide)).trans h15_18
  have h16_21 : s16.getReg .x21 = BitVec.ofNat 64 pos := (hr16 .x21 (by decide)).trans h15_21
  have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide)).trans h15_29
  have h16_30 : s16.getReg .x30 = s0.getReg .x30 := (hr16 .x30 (by decide)).trans h15_30
  obtain ⟨s17, hc16, hpc17, hm16, hr17_21, hr17⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4623) (by omega)
    .x21 .x21 .x22 (by decide) p7.tail.tail.head s16 hpc16
  have h17_21 : s17.getReg .x21 = BitVec.ofNat 64 (pos + u) := by rw [hr17_21, h16_21, h16_22]; exact bv_add_nat
  have h17_18 : s17.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr17 .x18 (by decide)).trans h16_18
  have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 heap := (hr17 .x29 (by decide)).trans h16_29
  have h17_30 : s17.getReg .x30 = s0.getReg .x30 := (hr17 .x30 (by decide)).trans h16_30
  obtain ⟨s18, hc17, hpc18, hm17, hr18_21, hr18⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4624) (by omega)
    .x21 .x21 (by decide) 1 p7.tail.tail.tail.head s17 hpc17
  have h18_21 : s18.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := by rw [hr18_21, h17_21]; exact bv_add_one
  have h18_18 : s18.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr18 .x18 (by decide)).trans h17_18
  have h18_29 : s18.getReg .x29 = BitVec.ofNat 64 heap := (hr18 .x29 (by decide)).trans h17_29
  have h18_30 : s18.getReg .x30 = s0.getReg .x30 := (hr18 .x30 (by decide)).trans h17_30
  obtain ⟨s19, hc18, hpc19, hm18, hr19_19, hr19⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4625) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p8 s18 hpc18 h18_29 h18_21
  have h19_18 : s19.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr19 .x18 (by decide) (by decide)).trans h18_18
  have h19_29 : s19.getReg .x29 = BitVec.ofNat 64 heap := (hr19 .x29 (by decide) (by decide)).trans h18_29
  have h19_30 : s19.getReg .x30 = s0.getReg .x30 := (hr19 .x30 (by decide) (by decide)).trans h18_30
  obtain ⟨s20, hc19, hpc20, hm19, hr20_20, hr20⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4638) (by omega)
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
  have hD_lt_nat := det_natAbs_lt_limbAt hm256 ctx.kLe ctx.boundary ctx.detPow ⟨pos + u + 1, by have := ctx.stopLe; omega⟩
  have hn1_le : n1 ≤ L := by
    apply hreal20.usedLength_le hD_p trivial hL_pos
    rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]; exact hD_lt_nat
  obtain ⟨s21, ms1, mc1, hmul, hms1, hmc1⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4644) (by omega)
    p10.head s20 hpc20 hreal20 ctx.acc (.bkz ⟨.bkzSmall, 0⟩) (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 0⟩)
    hSm0_p (Or.inr rfl) hD_p trivial hW0_p (by intro h; cases h) (by intro h; cases h) h20_18 h20_19 hr20_20 m1 n1 rfl rfl (by change m1 + n1 ≤ 172720; omega)
  have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 heap := (hmul.registers .x29 (Or.inl rfl)).trans h20_29
  have h21_30 : s21.getReg .x30 = s0.getReg .x30 := (hmul.registers .x30 (Or.inr rfl)).trans h20_30
  let cells2 := updateMap cells1 (.base ⟨.wide, 0⟩) (D * (zCur + stepCur))
  have hreal21 : RealizesLive cfg s21 heap live1 cells2 words3 := by
    have heq : cells1 (.bkz ⟨.bkzSmall, 0⟩) * cells1 (.base ⟨.determinant, pos + u + 1⟩) = D * (zCur + stepCur) := by
      rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]
      simp only [cells1, updateMap, ↓reduceIte]; unfold D blockD1; ring
    simpa only [cells2, heq, addLive] using hmul.realizes
  have hcf_0_21 : ControlFrame s0 s21 heap := (hcf_0_13.trans (CellControl64.of_memory hm13_20)).trans hmul.controls
  -- Stage 3 (`4645..4673`): `wide[1] := wide[0] + bkzC[u]`; `JAL IDX_ENUM_TEST_N`
  obtain ⟨s22, hc21, hpc22, hm21, hr22_18, hr22⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4645) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p11 s21 hmul.pc h21_29
  have h22_29 : s22.getReg .x29 = BitVec.ofNat 64 heap := (hr22 .x29 (by decide)).trans h21_29
  have h22_30 : s22.getReg .x30 = s0.getReg .x30 := (hr22 .x30 (by decide)).trans h21_30
  obtain ⟨s23, hc22, hpc23, hm22, hr23_21, hr23⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4651) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p12.head s22 hpc22 h22_29 ctx.acc
  have h23_21 : s23.getReg .x21 = BitVec.ofNat 64 u := hr23_21.trans ((congrFun hm21 _).trans ((hcf_0_21 SLOT_U (by unfold SLOT_U; omega)).trans hU))
  have h23_18 : s23.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr23 .x18 (by decide)).trans hr22_18
  have h23_29 : s23.getReg .x29 = BitVec.ofNat 64 heap := (hr23 .x29 (by decide)).trans h22_29
  have h23_30 : s23.getReg .x30 = s0.getReg .x30 := (hr23 .x30 (by decide)).trans h22_30
  obtain ⟨s24, hc23, hpc24, hm23, hr24_19, hr24⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4652) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
    (bkzRegion_base_add_16_lt cfg ctx.cfgValid .bkzC) (bkzCellKind_stride_lt cfg ctx.cfgValid .bkzC) p13 s23 hpc23 h23_29 h23_21
  have h24_18 : s24.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr24 .x18 (by decide) (by decide)).trans h23_18
  have h24_29 : s24.getReg .x29 = BitVec.ofNat 64 heap := (hr24 .x29 (by decide) (by decide)).trans h23_29
  have h24_30 : s24.getReg .x30 = s0.getReg .x30 := (hr24 .x30 (by decide) (by decide)).trans h23_30
  obtain ⟨s25, hc24, hpc25, hm24, hr25_20, hr25⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4665) (by omega)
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
      have h60 : (zCur + stepCur).natAbs < 2 ^ 60 := by exact_mod_cast hzNext_small
      omega
    calc D.natAbs * (zCur + stepCur).natAbs < 2 ^ (32 * L) * 2 ^ 64 := Nat.mul_lt_mul'' hD_lt_nat hzn
      _ = 2 ^ (32 * (L + 2)) := by rw [← Nat.pow_add, show 32 * L + 64 = 32 * (L + 2) by ring]
  have hn2_le : n2 ≤ L + 2 := hreal25.usedLength_le hCu_p (Or.inl hLiveCu) (by omega) (by rw [hc2_Cu]; exact hC_nat)
  obtain ⟨s26, cAdd, hadd, hcAdd⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4671) (by omega)
    p15.head s25 hpc25 hreal25 ctx.acc (.base ⟨.wide, 0⟩) (.bkz ⟨.bkzC, u⟩) (.base ⟨.wide, 1⟩)
    hW0_p trivial hCu_p (Or.inl hLiveCu) hW1_p (by intro h; cases h) (by intro h; cases h) h25_18 h25_19 hr25_20 m2 n2 rfl rfl (by change max m2 n2 + 1 ≤ 172720; omega)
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
    by unfold blk14CyclesBoundAt; omega, by unfold blk14CyclesBoundAt; omega, hpc27, ?_,
    fun _ h => Or.inl h, (BaseNonWideEq.update_bkz.trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide,
    by simp [cells3, updateMap, D],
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

/-! ### Block 15: `blk15_enumDone` (`4673..4676`) -/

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
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4674) (by unfold IDX_ENUM_DONE; rfl)
  have ⟨p1, _⟩ := hslices.seq_cons_eq (next := 4676) (by rw [len_gateNe])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4673) (by omega)
    .x21 (by decide) (by unfold SLOT_FOUND; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 (if found then 1 else 0) := hr1_21.trans hFd
  obtain ⟨s2, gs, hc1, hgs, hpc2, hm1, hr2⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_NO_IMPROVE; omega) .x21 .x0 p1 s1 hpc1
  have hpc_eq : s2.pc = pcAt (if found then IDX_INSERT_COPY_NEG else IDX_NO_IMPROVE) := by
    cases found
    · have h0 : s1.getReg .x21 = s1.getReg .x0 := by rw [h1_21, getReg_x0]; rfl
      simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte] at hpc2; exact hpc2
    · have h1 : s1.getReg .x21 ≠ s1.getReg .x0 := by rw [h1_21, getReg_x0]; decide
      rw [ite_eq_left h1] at hpc2; exact hpc2
  have hgs_le : gs ≤ 2 := by rw [hgs]; split_ifs <;> omega
  exact ⟨s2, _, hc0.trans hc1, by omega, hpc_eq, hm1.trans hm0,
    ((hr2 .x29).trans ((hr1 .x29 (by decide)).trans h29)).trans h29.symm,
    (hr2 .x30).trans (hr1 .x30 (by decide))⟩


end HermiteSVP.Bkz.EnumExecution
