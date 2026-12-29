import Submission.Babai.Contract

/-!
# `B3` Runtime `Tier1Safe` L1 Guard & Dyadic Shift Wrappers (`Tier1GuardCode`)

100% relocatable RV64IM subroutines (zero hardcoded PCs, zero `DIVU`/`REMU`, zero `by simp`,
preserves `IsBabaiSaved` = `x0..x4, x8..x9, x18..x27`):

1. **`tier1Safe_of_l1_bound`** (`B3`): Pure-Mathlib lemma proving that ANY vector `v : Fin d → Int`
   satisfying `∑ j, (v j).natAbs ≤ 2^60` automatically satisfies ALL 3 clauses of
   `Submission.Babai.Tier1Safe st v` on **100% of random tapes** whenever `|st.M j k| ≤ 2^62`
   (which holds for every size-reduced `P = 63` matrix via `tier1_M_bounds_of_size_reduced`).
2. **`l1_bound_of_size_reduced`**: Proves the guard NEVER triggers inside the Babai Euclidean ball
   `gsNorm r mu v ≤ R` whenever `(3/2)^(d-1) * (R / r_min) ≤ 2^59` (satisfied across ALL `40 ≤ k ≤ 65`
   with `≥ 3.66` bits headroom since `(3/2)^64 * 2^{17.90} < 2^{55.35}`).
3. **`tier1GuardCode` (19 instrs, `≤ 9 * d + 8` cycles):** Branchless 3-instr exact `|x|` (`SRAI`,
   `XOR`, `SUB` — exact even for `x = -2^63`) checking `∑_{j=0}^{d-1} |v[j]| ≤ 2^60` with zero
   wraparound. Returns `a0 = 1#64` iff `∑ |v[j]| ≤ 2^60`, else `0#64` (caller HALTs `.failure`).
4. **`vecRShiftCode` (10 instrs, `≤ 6 * d + 4` cycles):** Computes `dst[j] := src[j] >>_a shamt`
   (exact floor division by `2^shamt`, works disjoint or in-place) for `v = w >> shift_m`.
5. **`vecLShiftCode` (10 instrs, `≤ 6 * d + 4` cycles):** Computes `dst[j] := src[j] << shamt`
   (works disjoint or in-place) for `w = v << shift_m` after `babaiDecodeCode`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

-- =====================================================================
-- Section 1: Pure `B3` `Tier1Safe` Bridge from Runtime `∑ |v_j| ≤ 2^60`
-- =====================================================================

/-- **Runtime `B3` `Tier1Safe` Certificate (100% of random tapes):**
If `st.M j k` fits in signed `int64` (`-(2^63) ≤ st.M j k < 2^63`, automatic for `P = 63`
approximate size-reduced `|μ| ≤ 501/1000`) and `∑ j, (v j).natAbs ≤ 2^60`, then `Tier1Safe st v` holds! -/
theorem tier1Safe_of_l1_bound {d : Nat} (st : Babai2MParams d) (v : Fin d → Int)
    (hM : ∀ j k : Fin d, k < j → -(2 ^ 63 : Int) ≤ st.M j k ∧ st.M j k < 2 ^ 63)
    (hl1 : (∑ j : Fin d, (v j).natAbs) ≤ 2 ^ 60) :
    Tier1Safe st v := by
  have hv_abs : ∀ k : Fin d, (v k).natAbs ≤ 2 ^ 60 := fun k =>
    (Finset.single_le_sum (f := fun j : Fin d => (v j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hl1
  have hv_60 : ∀ k : Fin d, -(2 ^ 60 : Int) ≤ v k ∧ v k ≤ 2 ^ 60 := fun k => by
    have hle : |v k| ≤ (2 ^ 60 : Int) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hv_abs k
    exact abs_le.mp hle
  have hacc_124 : ∀ k : Fin d,
      -(2 ^ 124 : Int) ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), st.M j k * v j) + (st.ps k).offset 63 ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), st.M j k * v j) + (st.ps k).offset 63 <
        2 ^ 124 := fun k => by
    have hsub_nat :
        (∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), (v j).natAbs) ≤ 2 ^ 60 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)).trans hl1
    have hsum_abs :
        |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), st.M j k * v j| ≤ (2 ^ 123 : Int) := by
      calc |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), st.M j k * v j|
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), |st.M j k * v j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), (2 ^ 63 : Int) * ((v j).natAbs : Int) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_filter] at hj
              rw [abs_mul, Int.abs_eq_natAbs (v j)]
              have hMb := hM j k hj.2
              have hMabs : |st.M j k| ≤ (2 ^ 63 : Int) := abs_le.mpr ⟨hMb.1, hMb.2.le⟩
              exact mul_le_mul_of_nonneg_right hMabs (Int.natCast_nonneg _)
        _ = (2 ^ 63 : Int) * ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), ((v j).natAbs : Int) := by
              rw [← Finset.mul_sum]
        _ ≤ (2 ^ 63 : Int) * (2 ^ 60 : Int) := by
              have hcast : (∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), ((v j).natAbs : Int)) ≤
                  (2 ^ 60 : Int) := by
                rw [← Nat.cast_sum]; exact_mod_cast hsub_nat
              exact mul_le_mul_of_nonneg_left hcast (by positivity)
        _ = (2 ^ 123 : Int) := by rw [← pow_add]
    have hsum_bounds := abs_le.mp hsum_abs
    have hoff_bound : (0 : Int) ≤ (st.ps k).offset 63 ∧ (st.ps k).offset 63 ≤ (2 ^ 62 : Int) := by
      unfold RiceCoordParam.offset; cases (st.ps k).centered
      · exact ⟨le_rfl, pow_nonneg (by norm_num) 62⟩
      · exact ⟨pow_nonneg (by norm_num) 62, le_rfl⟩
    have h2_124 : (2 : Int) ^ 124 = 2 * (2 : Int) ^ 123 := by rw [pow_succ]; ring
    have h62_lt : (2 : Int) ^ 62 < (2 : Int) ^ 123 := pow_lt_pow_right₀ (by norm_num) (by decide)
    exact ⟨by linarith, by linarith⟩
  have h60_63 : (2 : Int) ^ 60 < (2 : Int) ^ 63 := pow_lt_pow_right₀ (by norm_num) (by decide)
  have h124_126 : (2 : Int) ^ 124 < (2 : Int) ^ 126 := pow_lt_pow_right₀ (by norm_num) (by decide)
  refine ⟨fun k => ⟨by linarith [(hv_60 k).1], by linarith [(hv_60 k).2]⟩,
    fun k => ⟨by linarith [(hacc_124 k).1], by linarith [(hacc_124 k).2]⟩, fun k => ?_⟩
  unfold babaiEncodeQOff babaiRoundSumOff
  dsimp only
  set A : Int :=
    (∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), st.M j k * v j) + (st.ps k).offset 63
  have hack := hacc_124 k
  have hvk := hv_60 k
  have h263_pos : (0 : Int) < (2 : Int) ^ 63 := pow_pos (by norm_num) 63
  have hmul_eq : (2 : Int) ^ 61 * (2 : Int) ^ 63 = (2 : Int) ^ 124 := by rw [← pow_add]
  have hc_lo : -((2 : Int) ^ 61) ≤ A / (2 : Int) ^ 63 := by
    rw [Int.le_ediv_iff_mul_le h263_pos]
    have h1 : -((2 : Int) ^ 61) * (2 : Int) ^ 63 = -((2 : Int) ^ 124) := by rw [neg_mul, hmul_eq]
    linarith [hack.1]
  have hc_hi : A / (2 : Int) ^ 63 < (2 : Int) ^ 61 := by
    rw [Int.ediv_lt_iff_lt_mul h263_pos, hmul_eq]
    exact hack.2
  have hsum_lt : (2 : Int) ^ 60 + (2 : Int) ^ 61 < (2 : Int) ^ 63 := by norm_num
  exact ⟨by linarith, by linarith⟩

/-- **Zero False Positives Inside the Babai Euclidean Ball:**
Whenever `gsNorm r mu v ≤ R` on a size-reduced basis with
`(3 / 2)^(d - 1) * (R / r_min) ≤ 2^59`, the runtime L1 guard `∑ |v_j| ≤ 2^60` ALWAYS passes! -/
theorem l1_bound_of_size_reduced {d : Nat} (hd : 0 < d)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (v : Fin d → Int) {r_min R : ℝ}
    (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2)
    (hR : gsNorm r mu v ≤ R)
    (hBound : (3 / 2 : ℝ) ^ (d - 1) * (R / r_min) ≤ (2 : ℝ) ^ 59) :
    (∑ j : Fin d, (v j).natAbs) ≤ 2 ^ 60 := by
  let k0 : Fin d := ⟨0, hd⟩
  have hR0 : 0 ≤ R := (gsNorm_nonneg r mu v).trans hR
  -- Split `Finset.univ` into `{k0}` and `{j | k0 < j}`
  have hpart : (Finset.univ : Finset (Fin d)) =
      insert k0 (Finset.univ.filter (fun j : Fin d => k0 < j)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases h0 : j = k0
    · exact Or.inl h0
    · right
      have hne : j.val ≠ 0 := fun hv => h0 (Fin.ext hv)
      exact Nat.pos_of_ne_zero hne
  have hnotmem : k0 ∉ Finset.univ.filter (fun j : Fin d => k0 < j) := by
    simp only [Finset.mem_filter, lt_self_iff_false, and_false, not_false_eq_true]
  -- Bound `|v k0| ≤ 2^59`
  have hcs := abs_w_le_cauchy_schwarz r mu v hrmin hr hmu hR k0
  have hpow_ge1 : (1 : ℝ) ≤ (9 / 4 : ℝ) ^ (d - 1) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9 / 4)
  have hrad_le : (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ (d - 1) + 4 / 5 ≤ ((3 / 2 : ℝ) ^ (d - 1)) ^ 2 := by
    have hsq : ((3 / 2 : ℝ) ^ (d - 1)) ^ 2 = (9 / 4 : ℝ) ^ (d - 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith
  have hsqrt_le : Real.sqrt ((1 / 5 : ℝ) * (9 / 4 : ℝ) ^ (d - 1) + 4 / 5) ≤ (3 / 2 : ℝ) ^ (d - 1) := by
    calc Real.sqrt ((1 / 5 : ℝ) * (9 / 4 : ℝ) ^ (d - 1) + 4 / 5)
        ≤ Real.sqrt (((3 / 2 : ℝ) ^ (d - 1)) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = (3 / 2 : ℝ) ^ (d - 1) := Real.sqrt_sq (by positivity)
  have hv0_le : |(v k0 : ℝ)| ≤ (2 : ℝ) ^ 59 := by
    have h1 : |(v k0 : ℝ)| ≤ (3 / 2 : ℝ) ^ (d - 1) * (R / r_min) := by
      simpa only [k0, Nat.sub_zero] using
        hcs.trans (mul_le_mul_of_nonneg_right hsqrt_le (div_nonneg hR0 (le_of_lt hrmin)))
    exact h1.trans hBound
  -- Bound `∑_{j > 0} |v j| ≤ (2 / √5) * 2^59 ≤ 2^59`
  have htail := sum_abs_w_gt_le_simple r mu v hrmin hr hmu hR k0
  have h2_le_sqrt5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h4]; exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv_le1 : (2 : ℝ) / Real.sqrt 5 ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr h2_le_sqrt5
  have htail_le : ∑ j ∈ Finset.univ.filter (fun j : Fin d => k0 < j), |(v j : ℝ)| ≤ (2 : ℝ) ^ 59 := by
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin d => k0 < j), |(v j : ℝ)| ≤
        (2 / Real.sqrt 5) * ((3 / 2 : ℝ) ^ (d - 1) * (R / r_min)) := by
      simpa only [k0, Nat.sub_zero, mul_assoc] using htail
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin d => k0 < j), |(v j : ℝ)|
        ≤ (2 / Real.sqrt 5) * ((3 / 2 : ℝ) ^ (d - 1) * (R / r_min)) := h1
      _ ≤ 1 * (2 : ℝ) ^ 59 :=
            mul_le_mul hdiv_le1 hBound (by positivity) (by norm_num)
      _ = (2 : ℝ) ^ 59 := one_mul _
  -- Combine into `∑_{j : Fin d} (v j).natAbs ≤ 2^60`
  have hreal_sum : ((∑ j : Fin d, (v j).natAbs : Nat) : ℝ) ≤ (2 : ℝ) ^ 60 := by
    have hcast_eq : ((∑ j : Fin d, (v j).natAbs : Nat) : ℝ) = ∑ j : Fin d, |(v j : ℝ)| := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    rw [hcast_eq, hpart, Finset.sum_insert hnotmem]
    have h60 : (2 : ℝ) ^ 60 = (2 : ℝ) ^ 59 + (2 : ℝ) ^ 59 := by
      rw [show (60 : Nat) = 59 + 1 by rfl, pow_succ]; ring
    linarith
  have hcast60 : (((2 ^ 60 : Nat) : ℝ)) = (2 : ℝ) ^ 60 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [← hcast60] at hreal_sum
  exact Nat.cast_le.mp hreal_sum

/-- **Approximate Size-Reduced (`|μ| ≤ 501/1000`) Zero False Positives Variant (`#204`):**
Matches `GenFPLLL` / `Step1Trial`'s `FPCholeskyInvGen.hmu : |μ| ≤ 501/1000` directly!
Whenever `(1501 / 1000)^d * (R / r_min) ≤ 2^59`, the runtime L1 guard `∑ |v_j| ≤ 2^60` ALWAYS passes. -/
theorem l1_bound_of_approx_size_reduced {d : Nat}
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (v : Fin d → Int) {r_min R : ℝ}
    (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 501 / 1000)
    (hR : gsNorm r mu v ≤ R)
    (hBound : (1501 / 1000 : ℝ) ^ d * (R / r_min) ≤ (2 : ℝ) ^ 59) :
    (∑ j : Fin d, (v j).natAbs) ≤ 2 ^ 60 := by
  set M : ℝ := R / r_min
  have hR0 : 0 ≤ R := (gsNorm_nonneg r mu v).trans hR
  have hM0 : 0 ≤ M := div_nonneg hR0 hrmin.le
  have hcoord : ∀ k : Fin d, |(v k : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ)| ≤ M := by
    intro k
    have hsq1 : (r k * ((v k : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ))) ^ 2 ≤
        (gsNorm r mu v) ^ 2 := by
      unfold gsNorm
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Finset.single_le_sum (f := fun i : Fin d =>
        (r i * ((v i : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), mu j i * (v j : ℝ))) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have hsq2 : (gsNorm r mu v) ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [gsNorm_nonneg r mu v]) hR
    have habs : |r k * ((v k : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ))| ≤ R :=
      (abs_le_of_sq_le_sq (hsq1.trans hsq2) hR0)
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hrmin (hr k))] at habs
    have hrm : r_min * |(v k : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ)| ≤ R :=
      (mul_le_mul_of_nonneg_right (hr k) (abs_nonneg _)).trans habs
    exact (le_div_iff₀ hrmin).mpr (by linarith)
  have htail : ∀ t, t ≤ d →
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => d - t ≤ j.val), |(v j : ℝ)| ≤
        2 * ((1501 / 1000 : ℝ) ^ t - 1) * M := by
    intro t
    induction t with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun j : Fin d => d - 0 ≤ j.val) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero, Finset.notMem_empty, iff_false]
        exact not_le_of_gt j.isLt
      rw [hempty, Finset.sum_empty, pow_zero, sub_self, mul_zero, zero_mul]
    | succ s ih =>
      intro hs
      have ihs := ih (by omega)
      let k : Fin d := ⟨d - (s + 1), by omega⟩
      have hsplit : Finset.univ.filter (fun j : Fin d => d - (s + 1) ≤ j.val) =
          insert k (Finset.univ.filter (fun j : Fin d => d - s ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k]; omega
      have hnotmem : k ∉ Finset.univ.filter (fun j : Fin d => d - s ≤ j.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]; omega
      have hgtEq : Finset.univ.filter (fun j : Fin d => k < j) =
          Finset.univ.filter (fun j : Fin d => d - s ≤ j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, k]; omega
      have hvk : |(v k : ℝ)| ≤ M + (501 / 1000 : ℝ) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => d - s ≤ j.val), |(v j : ℝ)| := by
        have htri : |(v k : ℝ)| ≤
            |(v k : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ)| +
            |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ)| := by
          have := abs_add_le ((v k : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ))
            (-(∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ)))
          simpa only [add_neg_cancel_right, abs_neg] using this
        have hsum : |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ)| ≤
            (501 / 1000 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), |(v j : ℝ)| := by
          calc |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (v j : ℝ)|
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), |mu j k * (v j : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), (501 / 1000 : ℝ) * |(v j : ℝ)| := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hmu j k (Finset.mem_filter.mp hj).2) (abs_nonneg _)
            _ = (501 / 1000 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), |(v j : ℝ)| := by
                  rw [← Finset.mul_sum]
        have hck := hcoord k
        rw [hgtEq] at hck hsum htri; linarith only [hck, htri, hsum]
      rw [hsplit, Finset.sum_insert hnotmem]
      have hstep : (1501 / 1000 : ℝ) * (2 * ((1501 / 1000 : ℝ) ^ s - 1) * M) + M =
          2 * ((1501 / 1000 : ℝ) ^ (s + 1) - 1) * M - (2 / 1000 : ℝ) * M := by
        rw [pow_succ]; ring
      have h1 := mul_le_mul_of_nonneg_left ihs (by norm_num : (0 : ℝ) ≤ 1501 / 1000)
      linarith only [hvk, h1, hstep, hM0]
  have hall : (Finset.univ : Finset (Fin d)) = Finset.univ.filter (fun j : Fin d => d - d ≤ j.val) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_filter, Nat.sub_self, Nat.zero_le, and_self]
  have hreal_sum : ((∑ j : Fin d, (v j).natAbs : Nat) : ℝ) ≤ (2 : ℝ) ^ 60 := by
    have hcast_eq : ((∑ j : Fin d, (v j).natAbs : Nat) : ℝ) = ∑ j : Fin d, |(v j : ℝ)| := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    rw [hcast_eq, hall]
    have htd := htail d le_rfl
    have h60 : (2 : ℝ) ^ 60 = 2 * (2 : ℝ) ^ 59 := by rw [show (60 : Nat) = 59 + 1 by rfl, pow_succ]; ring
    linarith [htd, hBound, hM0, h60]
  have hcast60 : (((2 ^ 60 : Nat) : ℝ)) = (2 : ℝ) ^ 60 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [← hcast60] at hreal_sum
  exact Nat.cast_le.mp hreal_sum

-- =====================================================================
-- Section 2: BitVec Arithmetic Helpers (`abs`, `SRA`, `SLL`)
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

/-- Exact branchless 64-bit absolute value: for ALL `2^64` values of `x : BitVec 64`
(including `INT64_MIN = -2^63`), `((x ^^^ (x >>_a 63)) - (x >>_a 63)).toNat = x.toInt.natAbs`! -/
theorem bv64_abs_exact (x : BitVec 64) :
    let m := BitVec.sshiftRight x 63
    ((x ^^^ m) - m).toNat = x.toInt.natAbs := by
  dsimp only
  have hm := bv64_srai63_toNat x
  have hxlt := x.isLt
  rw [bv64_toInt_eq x]
  by_cases h : x.toNat < 2 ^ 63
  · simp only [h, ↓reduceIte] at hm ⊢
    have hm0 : BitVec.sshiftRight x 63 = 0#64 := BitVec.eq_of_toNat_eq hm
    rw [hm0, BitVec.xor_zero, BitVec.sub_zero]
    exact (Int.natAbs_natCast x.toNat).symm
  · simp only [h, ↓reduceIte] at hm ⊢
    have hmAll : BitVec.sshiftRight x 63 = BitVec.allOnes 64 :=
      BitVec.eq_of_toNat_eq (by rw [hm]; decide)
    rw [hmAll, BitVec.xor_allOnes, BitVec.toNat_sub, BitVec.toNat_not]
    have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
    rw [hall]
    have hnat : (2 ^ 64 - (2 ^ 64 - 1) + (2 ^ 64 - 1 - x.toNat)) % 2 ^ 64 = 2 ^ 64 - x.toNat := by
      have hge : 2 ^ 63 ≤ x.toNat := Nat.le_of_not_lt h
      rw [show 2 ^ 64 - (2 ^ 64 - 1) + (2 ^ 64 - 1 - x.toNat) = 2 ^ 64 - x.toNat by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnat]
    have hge : 2 ^ 63 ≤ x.toNat := Nat.le_of_not_lt h
    have hneg : (x.toNat : Int) - ((2 ^ 64 : Nat) : Int) = -(((2 ^ 64 - x.toNat : Nat) : Int)) := by
      omega
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]

/-- Exact signed left shift when the shifted product stays inside `[-2^63, 2^63)`. -/
theorem bv64_sll_toInt {x : BitVec 64} {k : Nat} (_hk : k < 64)
    (hlo : -(2 ^ 63 : Int) ≤ x.toInt * (2 ^ k : Int))
    (hhi : x.toInt * (2 ^ k : Int) < (2 ^ 63 : Int)) :
    (x <<< k).toInt = x.toInt * (2 ^ k : Int) := by
  have hx := x.isLt
  have hmod : ((x <<< k).toNat : Int) % (2 ^ 64 : Int) = (x.toInt * (2 ^ k : Int)) % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv64_toInt_eq x]
    have h1 : (((x.toNat * 2 ^ k) % 2 ^ 64 : Nat) : Int) =
        ((x.toNat : Int) * (2 ^ k : Int)) % (2 ^ 64 : Int) := by push_cast; omega
    rw [h1, Int.emod_emod]
    by_cases h : x.toNat < 2 ^ 63
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      have hdiff : (x.toNat : Int) * (2 ^ k : Int) -
          ((x.toNat : Int) - ((2 ^ 64 : Nat) : Int)) * (2 ^ k : Int) =
          (2 ^ 64 : Int) * (2 ^ k : Int) := by push_cast; ring
      rw [hdiff, Int.mul_emod_right]
  have hlt64 := (x <<< k).isLt
  rw [bv64_toInt_eq (x <<< k)]
  have hm1 : ((x <<< k).toNat : Int) % (2 ^ 64 : Int) = ((x <<< k).toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt64)
  rw [hm1] at hmod
  by_cases hv : 0 ≤ x.toInt * (2 ^ k : Int)
  · rw [Int.emod_eq_of_lt hv (by omega)] at hmod
    have hlt63 : (x <<< k).toNat < 2 ^ 63 := by
      have : ((x <<< k).toNat : Int) < (2 ^ 63 : Int) := by omega
      exact_mod_cast this
    simp only [hlt63, ↓reduceIte]; exact hmod
  · have hvm : (x.toInt * (2 ^ k : Int)) % (2 ^ 64 : Int) =
        x.toInt * (2 ^ k : Int) + (2 ^ 64 : Int) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hvm] at hmod
    have hge63 : ¬((x <<< k).toNat < 2 ^ 63) := fun hlt63 => by
      have : ((x <<< k).toNat : Int) < (2 ^ 63 : Int) := by exact_mod_cast hlt63
      omega
    simp only [hge63, ↓reduceIte]; push_cast; omega

-- =====================================================================
-- Section 3: Relocatable `tier1GuardCode` (19 Instrs, `≤ 9 * d + 8` Cycles)
-- =====================================================================

/-- Relocatable 19-instruction RV64IM L1 guard checking `∑_{j=0}^{d-1} |v[j]| ≤ 2^60`.
Calling convention: `a0 (x10) = vPtr`, `a1 (x11) = d`, `ra (x1) = pcAt ret`.
Returns `a0 = 1#64` iff `∑ |v[j]| ≤ 2^60`, else `a0 = 0#64`. Zero memory writes; preserves `IsBabaiSaved`. -/
def tier1GuardCode : List Instruction :=
  [ .base (.ADDI .x13 .x0  (1 : BitVec 12))          -- 0:  1
  , .base (.SLLI .x13 .x13 (60#6))                   -- 1:  lim = 2^60
  , .base (.ADDI .x12 .x0  (0 : BitVec 12))          -- 2:  acc = 0
  , .base (.SLLI .x14 .x11 (3 : BitVec 6))           -- 3:  8 * d
  , .base (.ADD  .x14 .x10 .x14)                     -- 4:  vEnd = vPtr + 8 * d
  , .base (.BEQ  .x10 .x14 (relBranchOff 5 15))      -- 5:  if cur == vEnd goto ok (15)
  , .base (.LD   .x5  .x10 (0 : BitVec 12))          -- 6:  x = *cur
  , .base (.SRAI .x6  .x5  (63#6))                   -- 7:  mask = x >>_a 63
  , .base (.XOR  .x5  .x5  .x6)                      -- 8:  x ^ mask
  , .base (.SUB  .x5  .x5  .x6)                      -- 9:  u = |x|
  , .base (.BLTU .x13 .x5  (relBranchOff 10 17))     -- 10: if 2^60 < u goto fail (17)
  , .base (.ADD  .x12 .x12 .x5)                      -- 11: acc += u
  , .base (.BLTU .x13 .x12 (relBranchOff 12 17))     -- 12: if 2^60 < acc goto fail (17)
  , .base (.ADDI .x10 .x10 (8 : BitVec 12))          -- 13: cur += 8
  , .base (.BNE  .x10 .x14 (relBranchOff 14 6))      -- 14: if cur != vEnd goto 6
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))          -- 15: ok: a0 = 1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 16: ret
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 17: fail: a0 = 0
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 18: ret
  ]

theorem tier1GuardCode_length : tier1GuardCode.length = 19 := rfl
theorem tier1GuardCode_encodable : tier1GuardCode.all isEncodable = true := by
  simp only [tier1GuardCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl

private theorem isBabaiSaved_ne_temps {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

/-- Helper: one coordinate check `[6..14]` (9 steps, either jumps to `fail` at `17` or advances `i → i + 1`). -/
private theorem tier1Guard_step {regions : MemoryRegions} {image : Image}
    {base vPtr d i acc : Nat} {s : State}
    (hslice : SliceAt image base tier1GuardCode)
    (hBuf : BufOk regions image vPtr d false)
    (hvEnd : vPtr + 8 * d < 2 ^ 64)
    (hi : i < d) (hacc : acc ≤ 2 ^ 60)
    (hpc : s.pc = pcAt (base + 6))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * i))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 acc)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 60))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (vPtr + 8 * d)) :
    let u := (rdW s (vPtr + 8 * i)).toInt.natAbs
    (2 ^ 60 < acc + u →
      ∃ sf : State, GuardedRunsLe regions image s sf 7 7 ∧
        sf.pc = pcAt (base + 17) ∧ sf.mem = s.mem ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r)) ∧
    (acc + u ≤ 2 ^ 60 →
      ∃ s' : State, GuardedRuns regions image s s' 9 9 ∧
        s'.pc = (if i + 1 < d then pcAt (base + 6) else pcAt (base + 15)) ∧
        s'.mem = s.mem ∧
        s'.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * (i + 1)) ∧
        s'.getReg .x12 = BitVec.ofNat 64 (acc + u) ∧
        s'.getReg .x13 = BitVec.ofNat 64 (2 ^ 60) ∧
        s'.getReg .x14 = BitVec.ofNat 64 (vPtr + 8 * d) ∧
        (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r)) := by
  have hlt64 := hBuf.lt_pow64
  have haddr : s.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (vPtr + 8 * i) := by
    rw [sext12_zero, BitVec.add_zero, hx10]
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc) hpc hBuf hi haddr (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc3) hpc3 (by decide)
  have hu_eq : (s4.getReg .x5).toNat = (rdW s (vPtr + 8 * i)).toInt.natAbs := by
    have h6eq : s2.getReg .x6 = BitVec.sshiftRight (rdW s (vPtr + 8 * i)) 63 := by
      rw [hx6_2, hx5_1]; rfl
    have h5eq : s3.getReg .x5 = rdW s (vPtr + 8 * i) ^^^ BitVec.sshiftRight (rdW s (vPtr + 8 * i)) 63 := by
      rw [hx5_3, hr2 .x5 (by decide), hx5_1, h6eq]
    rw [hx5_4, h5eq, hr3 .x6 (by decide), h6eq]
    exact bv64_abs_exact (rdW s (vPtr + 8 * i))
  have hx13_4 : s4.getReg .x13 = BitVec.ofNat 64 (2 ^ 60) :=
    (hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)))
  have hx12_4 : s4.getReg .x12 = BitVec.ofNat 64 acc :=
    (hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12)))
  have hx10_4 : s4.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * i) :=
    (hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))
  have hx14_4 : s4.getReg .x14 = BitVec.ofNat 64 (vPtr + 8 * d) :=
    (hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14)))
  have hmem4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hsav4 : ∀ r, IsBabaiSaved r → s4.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_temps hr
    exact (hr4 r hne.1).trans ((hr3 r hne.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.1)))
  have r04 := ((r1.thenDo r2).thenDo r3).thenDo r4
  have hx13_nat : (s4.getReg .x13).toNat = 2 ^ 60 := by
    rw [hx13_4, bv64_toNat_eq (by decide)]
  dsimp only
  set u := (rdW s (vPtr + 8 * i)).toInt.natAbs
  constructor
  · intro hover
    by_cases hu_big : 2 ^ 60 < u
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc4)
          hpc4 (by rw [hx13_nat, hu_eq]; exact hu_big)
          (pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨s5, (GuardedRunsLe.of_exact (r04.thenDo r5)).mono (by decide) (by decide),
        hpc5, hm5.trans hmem4, fun r hr => (hr5 r).trans (hsav4 r hr)⟩
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc4)
          hpc4 (by rw [hx13_nat, hu_eq]; omega)
      obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc5) hpc5 (by decide)
      have hx12_6eq : s6.getReg .x12 = BitVec.ofNat 64 (acc + u) := by
        rw [hx12_6, hr5 .x12, hx12_4, hr5 .x5]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv64_toNat_eq (by omega), hu_eq, bv64_toNat_eq (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have hx13_6 : s6.getReg .x13 = BitVec.ofNat 64 (2 ^ 60) :=
        (hr6 .x13 (by decide)).trans ((hr5 .x13).trans hx13_4)
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc6)
          hpc6 (by rw [hx13_6, hx12_6eq, bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]; exact hover)
          (pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨s7, (GuardedRunsLe.of_exact (((r04.thenDo r5).thenDo r6).thenDo r7)).mono (by decide) (by decide),
        hpc7, hm7.trans (hm6.trans (hm5.trans hmem4)),
        fun r hr => by
          have hne := isBabaiSaved_ne_temps hr
          exact (hr7 r).trans ((hr6 r hne.2.2.2.2.1).trans ((hr5 r).trans (hsav4 r hr)))⟩
  · intro hok
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
      step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc4)
        hpc4 (by rw [hx13_nat, hu_eq]; omega)
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc5) hpc5 (by decide)
    have hx12_6eq : s6.getReg .x12 = BitVec.ofNat 64 (acc + u) := by
      rw [hx12_6, hr5 .x12, hx12_4, hr5 .x5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv64_toNat_eq (by omega), hu_eq, bv64_toNat_eq (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hx13_6 : s6.getReg .x13 = BitVec.ofNat 64 (2 ^ 60) :=
      (hr6 .x13 (by decide)).trans ((hr5 .x13).trans hx13_4)
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
      step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc6)
        hpc6 (by rw [hx13_6, hx12_6eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]; exact hok)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc7)
        hpc7 (by decide) ((hr7 .x10).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10).trans hx10_4))) (by decide)
    have hx10_8eq : s8.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * (i + 1)) := by
      rw [hx10_8, show vPtr + 8 * i + 8 = vPtr + 8 * (i + 1) by omega]
    have hx14_8 : s8.getReg .x14 = BitVec.ofNat 64 (vPtr + 8 * d) :=
      (hr8 .x14 (by decide)).trans ((hr7 .x14).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14).trans hx14_4)))
    have hx12_8 : s8.getReg .x12 = BitVec.ofNat 64 (acc + u) :=
      (hr8 .x12 (by decide)).trans ((hr7 .x12).trans hx12_6eq)
    have hx13_8 : s8.getReg .x13 = BitVec.ofNat 64 (2 ^ 60) :=
      (hr8 .x13 (by decide)).trans ((hr7 .x13).trans hx13_6)
    have r08 := ((((r04.thenDo r5).thenDo r6).thenDo r7).thenDo r8)
    have hmem8 : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans hmem4)))
    have hsav8 : ∀ r, IsBabaiSaved r → s8.getReg r = s.getReg r := fun r hr => by
      have hne := isBabaiSaved_ne_temps hr
      exact (hr8 r hne.2.2.1).trans ((hr7 r).trans ((hr6 r hne.2.2.2.2.1).trans ((hr5 r).trans (hsav4 r hr))))
    by_cases hnext : i + 1 < d
    · have hne : s8.getReg .x10 ≠ s8.getReg .x14 := by
        rw [hx10_8eq, hx14_8]; intro he
        have := congrArg BitVec.toNat he
        rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc8)
          hpc8 hne (pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨s9, r08.thenDo r9, ?_, hm9.trans hmem8, (hr9 .x10).trans hx10_8eq,
        (hr9 .x12).trans hx12_8, (hr9 .x13).trans hx13_8, (hr9 .x14).trans hx14_8,
        fun r hr => (hr9 r).trans (hsav8 r hr)⟩
      simp only [hnext, ↓reduceIte]; exact hpc9
    · have heq : s8.getReg .x10 = s8.getReg .x14 := by
        rw [hx10_8eq, hx14_8, show i + 1 = d by omega]
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc8) hpc8 heq
      refine ⟨s9, r08.thenDo r9, ?_, hm9.trans hmem8, (hr9 .x10).trans hx10_8eq,
        (hr9 .x12).trans hx12_8, (hr9 .x13).trans hx13_8, (hr9 .x14).trans hx14_8,
        fun r hr => (hr9 r).trans (hsav8 r hr)⟩
      simp only [hnext, ↓reduceIte]; exact hpc9

/-- **Exact Specification of `tier1GuardCode` (`B3`):**
Runs in `≤ 9 * d + 8` steps and cycles, writes NO memory (`sf.mem = s.mem`), preserves `IsBabaiSaved`,
and returns `a0 = 1#64` iff `∑ j : Fin d, (readIntVec s vPtr d j).natAbs ≤ 2^60` (else `a0 = 0#64`). -/
theorem tier1Guard_spec {regions : MemoryRegions} {image : Image}
    {base vPtr d ret : Nat} {s : State}
    (hslice : SliceAt image base tier1GuardCode)
    (hBuf : BufOk regions image vPtr d false)
    (hvEnd : vPtr + 8 * d < 2 ^ 64)
    (hd : d < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 vPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 d) :
    ∃ sf : State, GuardedRunsLe regions image s sf (9 * d + 8) (9 * d + 8) ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      sf.getReg .x10 =
        (if (∑ j : Fin d, (readIntVec s vPtr d j).natAbs) ≤ 2 ^ 60 then 1#64 else 0#64) := by
  have hlt64 := hBuf.lt_pow64
  -- Prologue [0..4] (5 steps)
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx13_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx13_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx12_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx14_4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  have r05 := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
  have hmem5 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hsav5 : ∀ r, IsBabaiSaved r → s5.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_temps hr
    exact (hr5 r hne.2.2.2.2.2.2).trans ((hr4 r hne.2.2.2.2.2.2).trans
      ((hr3 r hne.2.2.2.2.1).trans ((hr2 r hne.2.2.2.2.2.1).trans (hr1 r hne.2.2.2.2.2.1))))
  have hx13_5 : s5.getReg .x13 = BitVec.ofNat 64 (2 ^ 60) := by
    have h2 : s2.getReg .x13 = BitVec.ofNat 64 (2 ^ 60) := by
      rw [hx13_2, hx13_1, sext12_one]; decide
    exact (hr5 .x13 (by decide)).trans ((hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans h2))
  have hx12_5 : s5.getReg .x12 = BitVec.ofNat 64 0 := by
    rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hx12_3, sext12_zero]
  have hx10_5 : s5.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact (hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans
      ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))))
  have hx14_5eq : s5.getReg .x14 = BitVec.ofNat 64 (vPtr + 8 * d) := by
    have hx11_3 : s3.getReg .x11 = BitVec.ofNat 64 d :=
      (hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))
    have hx10_4 : s4.getReg .x10 = BitVec.ofNat 64 vPtr :=
      (hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
        ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))
    rw [hx14_5, hx10_4, hx14_4, hx11_3, slli3_eq_mul8 hd, bv64_add]
  -- Epilogue helpers at pc 15 (return 1) and pc 17 (return 0)
  have hEpiOk : ∀ (st : State), st.pc = pcAt (base + 15) → st.mem = s.mem →
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRuns regions image st sf 2 2 ∧
        sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧ sf.getReg .x10 = 1#64 := by
    intro st hpcs hms hss
    obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpcs) hpcs (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct1) hpct1
        ((hrt1 .x1 (by decide)).trans ((hss .x1 (by decide)).trans hra)) hret
    refine ⟨t2, rt1.thenDo rt2, hpct2, hmt2.trans (hmt1.trans hms),
      fun r hr => (hrt2 r).trans ((hrt1 r (isBabaiSaved_ne_temps hr).2.2.1).trans (hss r hr)),
      by rw [hrt2 .x10, hx10_t1, sext12_one]⟩
  have hEpiFail : ∀ (st : State), st.pc = pcAt (base + 17) → st.mem = s.mem →
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRuns regions image st sf 2 2 ∧
        sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧ sf.getReg .x10 = 0#64 := by
    intro st hpcs hms hss
    obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpcs) hpcs (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct1) hpct1
        ((hrt1 .x1 (by decide)).trans ((hss .x1 (by decide)).trans hra)) hret
    refine ⟨t2, rt1.thenDo rt2, hpct2, hmt2.trans (hmt1.trans hms),
      fun r hr => (hrt2 r).trans ((hrt1 r (isBabaiSaved_ne_temps hr).2.2.1).trans (hss r hr)),
      by rw [hrt2 .x10, hx10_t1, sext12_zero]⟩
  -- Branch 5: empty vs non-empty
  by_cases hd0 : d = 0
  · subst hd0
    have heq : s5.getReg .x10 = s5.getReg .x14 := by rw [hx10_5, hx14_5eq]
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5)
        hpc5 heq (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rsf, hpcf, hmf, hsf, ha0f⟩ :=
      hEpiOk s6 hpc6 (hm6.trans hmem5) (fun r hr => (hr6 r).trans (hsav5 r hr))
    refine ⟨sf, (GuardedRunsLe.of_exact ((r05.thenDo r6).thenDo rsf)).mono (by decide) (by decide),
      hpcf, hmf, hsf, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le, ↓reduceIte]; exact ha0f
  · have hne : s5.getReg .x10 ≠ s5.getReg .x14 := by
      rw [hx10_5, hx14_5eq]; intro he
      have := congrArg BitVec.toNat he
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 hne
    -- Prefix sum `P n = ∑ j ∈ range n, |(rdW s (vPtr + 8*j)).toInt|`
    let P : Nat → Nat := fun n => ∑ j ∈ Finset.range n, (rdW s (vPtr + 8 * j)).toInt.natAbs
    have hP_fin : P d = ∑ j : Fin d, (readIntVec s vPtr d j).natAbs := by
      unfold P readIntVec
      refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq; exact congrArg Fin.val heq
      · intro j _; exact ⟨j.val, Finset.mem_range.mpr j.isLt, Fin.ext rfl⟩
      · intro _ _; rfl
    have hloop : ∀ n, n ≤ d →
        (∃ sf, 2 ^ 60 < P n ∧ GuardedRunsLe regions image s6 sf (9 * n) (9 * n) ∧
          sf.pc = pcAt (base + 17) ∧ sf.mem = s.mem ∧
          (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r)) ∨
        (∃ sm, P n ≤ 2 ^ 60 ∧ GuardedRuns regions image s6 sm (9 * n) (9 * n) ∧
          sm.pc = (if n < d then pcAt (base + 6) else pcAt (base + 15)) ∧
          sm.mem = s.mem ∧
          sm.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * n) ∧
          sm.getReg .x12 = BitVec.ofNat 64 (P n) ∧
          sm.getReg .x13 = BitVec.ofNat 64 (2 ^ 60) ∧
          sm.getReg .x14 = BitVec.ofNat 64 (vPtr + 8 * d) ∧
          (∀ r, IsBabaiSaved r → sm.getReg r = s.getReg r)) := by
      intro n
      induction n with
      | zero =>
        intro _
        right
        refine ⟨s6, by simp only [P, Finset.sum_range_zero, Nat.zero_le],
          GuardedRuns.zero regions image s6,
          by simp only [show 0 < d by omega, ↓reduceIte]; exact hpc6,
          hm6.trans hmem5, (hr6 .x10).trans hx10_5,
          by simp only [P, Finset.sum_range_zero]; exact (hr6 .x12).trans hx12_5,
          (hr6 .x13).trans hx13_5, (hr6 .x14).trans hx14_5eq,
          fun r hr => (hr6 r).trans (hsav5 r hr)⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨sf, hov, rf, hpcf, hmf, hsf⟩ |
          ⟨sm, hle, rm, hpcm, hmm, hx10m, hx12m, hx13m, hx14m, hsm⟩
        · left
          have hPn : P k ≤ P (k + 1) := by
            simp only [P, Finset.sum_range_succ]; omega
          exact ⟨sf, by omega, rf.mono (by omega) (by omega), hpcf, hmf, hsf⟩
        · have hpc6m : sm.pc = pcAt (base + 6) := by
            simpa only [show k < d by omega, ↓reduceIte] using hpcm
          have hstep := tier1Guard_step hslice hBuf hvEnd (by omega : k < d) hle
            hpc6m hx10m hx12m hx13m hx14m
          have hmem_rd : rdW sm (vPtr + 8 * k) = rdW s (vPtr + 8 * k) := by
            unfold rdW MachineState.getMem; rw [hmm]
          have hPsucc : P (k + 1) = P k + (rdW sm (vPtr + 8 * k)).toInt.natAbs := by
            rw [hmem_rd]; simp only [P, Finset.sum_range_succ]
          by_cases hov : 2 ^ 60 < P (k + 1)
          · left
            obtain ⟨sf, rf, hpcf, hmf, hsf⟩ := hstep.1 (by omega)
            exact ⟨sf, hov, ((GuardedRunsLe.of_exact rm).thenDo rf).mono (by omega) (by omega),
              hpcf, hmf.trans hmm, fun r hr => (hsf r hr).trans (hsm r hr)⟩
          · right
            obtain ⟨s', r', hpc', hm', hx10', hx12', hx13', hx14', hs'⟩ := hstep.2 (by omega)
            rw [← hPsucc] at hx12'
            exact ⟨s', by omega, rm.thenDo r', hpc', hm'.trans hmm, hx10', hx12', hx13', hx14',
              fun r hr => (hs' r hr).trans (hsm r hr)⟩
    rcases hloop d le_rfl with ⟨sf1, hov, rf1, hpcf1, hmf1, hsf1⟩ |
      ⟨sm, hle, rm, hpcm, hmm, _, _, _, _, hsm⟩
    · obtain ⟨sf, rsf, hpcf, hmf, hsf, ha0f⟩ := hEpiFail sf1 hpcf1 hmf1 hsf1
      refine ⟨sf, ((GuardedRunsLe.of_exact (r05.thenDo r6)).thenDo rf1 |>.thenDo
        (GuardedRunsLe.of_exact rsf)).mono (by omega) (by omega), hpcf, hmf, hsf, ?_⟩
      rw [← hP_fin]
      simp only [show ¬(P d ≤ 2 ^ 60) by omega, ↓reduceIte]; exact ha0f
    · have hpc15 : sm.pc = pcAt (base + 15) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcm
      obtain ⟨sf, rsf, hpcf, hmf, hsf, ha0f⟩ := hEpiOk sm hpc15 hmm hsm
      refine ⟨sf, (GuardedRunsLe.of_exact (((r05.thenDo r6).thenDo rm).thenDo rsf)).mono
        (by omega) (by omega), hpcf, hmf, hsf, ?_⟩
      rw [← hP_fin]
      simp only [hle, ↓reduceIte]; exact ha0f

-- =====================================================================
-- Section 4: Relocatable `vecRShiftCode` & `vecLShiftCode` (10 Instrs Each)
-- =====================================================================

/-- Relocatable 10-instruction arithmetic right-shift `dst[j] := src[j] >>_a shamt` (`j = 0..d-1`).
Works for BOTH disjoint buffers AND in-place (`dstPtr = srcPtr`)!
Calling convention: `a0 = srcPtr`, `a1 = dstPtr`, `a2 = d`, `a3 = shamt`, `ra = pcAt ret`. -/
def vecRShiftCode : List Instruction :=
  [ .base (.SLLI .x14 .x12 (3 : BitVec 6))          -- 0: 8 * d
  , .base (.ADD  .x14 .x10 .x14)                    -- 1: srcEnd = srcPtr + 8 * d
  , .base (.BEQ  .x10 .x14 (relBranchOff 2 9))      -- 2: if src == srcEnd goto ret (9)
  , .base (.LD   .x5  .x10 (0 : BitVec 12))         -- 3: x = *src
  , .base (.SRA  .x5  .x5  .x13)                    -- 4: x >>= shamt (arithmetic)
  , .base (.SD   .x11 .x5  (0 : BitVec 12))         -- 5: *dst = x
  , .base (.ADDI .x10 .x10 (8 : BitVec 12))         -- 6: src += 8
  , .base (.ADDI .x11 .x11 (8 : BitVec 12))         -- 7: dst += 8
  , .base (.BNE  .x10 .x14 (relBranchOff 8 3))      -- 8: if src != srcEnd goto 3
  , .base (.JALR .x0  .x1  (0 : BitVec 12))         -- 9: ret
  ]

/-- Relocatable 10-instruction left-shift `dst[j] := src[j] << shamt` (`j = 0..d-1`).
Works for BOTH disjoint buffers AND in-place (`dstPtr = srcPtr`)!
Calling convention: `a0 = srcPtr`, `a1 = dstPtr`, `a2 = d`, `a3 = shamt`, `ra = pcAt ret`. -/
def vecLShiftCode : List Instruction :=
  [ .base (.SLLI .x14 .x12 (3 : BitVec 6))          -- 0: 8 * d
  , .base (.ADD  .x14 .x10 .x14)                    -- 1: srcEnd = srcPtr + 8 * d
  , .base (.BEQ  .x10 .x14 (relBranchOff 2 9))      -- 2: if src == srcEnd goto ret (9)
  , .base (.LD   .x5  .x10 (0 : BitVec 12))         -- 3: x = *src
  , .base (.SLL  .x5  .x5  .x13)                    -- 4: x <<= shamt
  , .base (.SD   .x11 .x5  (0 : BitVec 12))         -- 5: *dst = x
  , .base (.ADDI .x10 .x10 (8 : BitVec 12))         -- 6: src += 8
  , .base (.ADDI .x11 .x11 (8 : BitVec 12))         -- 7: dst += 8
  , .base (.BNE  .x10 .x14 (relBranchOff 8 3))      -- 8: if src != srcEnd goto 3
  , .base (.JALR .x0  .x1  (0 : BitVec 12))         -- 9: ret
  ]

theorem vecRShiftCode_length : vecRShiftCode.length = 10 := rfl
theorem vecLShiftCode_length : vecLShiftCode.length = 10 := rfl
theorem vecRShiftCode_encodable : vecRShiftCode.all isEncodable = true := by
  simp only [vecRShiftCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl
theorem vecLShiftCode_encodable : vecLShiftCode.all isEncodable = true := by
  simp only [vecLShiftCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl

/-- Exact specification of `vecRShiftCode` (works for BOTH disjoint AND in-place `dstPtr = srcPtr`):
Runs in `≤ 6 * d + 4` steps/cycles, modifies ONLY `[dstPtr, dstPtr + 8 * d)`, preserves `IsBabaiSaved`,
and computes `readIntVec sf dstPtr d j = (readIntVec s srcPtr d j) / (2 ^ shamt : Int)`! -/
theorem vecRShift_spec {regions : MemoryRegions} {image : Image}
    {base srcPtr dstPtr d shamt ret : Nat} {s : State}
    (hslice : SliceAt image base vecRShiftCode)
    (hSrc : BufOk regions image srcPtr d false)
    (hDst : BufOk regions image dstPtr d true)
    (hsrcEnd : srcPtr + 8 * d < 2 ^ 64)
    (hOverlap : dstPtr = srcPtr ∨ dstPtr + 8 * d ≤ srcPtr ∨ srcPtr + 8 * d ≤ dstPtr)
    (hd : d < 2 ^ 61) (hsh : shamt < 64) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 srcPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 dstPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 d)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 shamt) :
    ∃ sf : State, GuardedRunsLe regions image s sf (6 * d + 4) (6 * d + 4) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf dstPtr (dstPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (∀ j : Fin d, rdW sf (dstPtr + 8 * j.val) =
        BitVec.sshiftRight (rdW s (srcPtr + 8 * j.val)) shamt) ∧
      readIntVec sf dstPtr d = fun j => (readIntVec s srcPtr d j) / (2 ^ shamt : Int) := by
  have hSrc64 := hSrc.lt_pow64
  have hDst64 := hDst.lt_pow64
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hx14_2eq : s2.getReg .x14 = BitVec.ofNat 64 (srcPtr + 8 * d) := by
    rw [hx14_2, hr1 .x10 (by decide), hx10, hx14_1, hx12, slli3_eq_mul8 hd, bv64_add]
  have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 (srcPtr + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact (hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)
  have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 (dstPtr + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact (hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)
  have hx13_2 : s2.getReg .x13 = BitVec.ofNat 64 shamt :=
    (hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)
  have hmem2 : s2.mem = s.mem := hm2.trans hm1
  have hsav2 : ∀ r, IsBabaiSaved r → s2.getReg r = s.getReg r := fun r hr =>
    (hr2 r (isBabaiSaved_ne_temps hr).2.2.2.2.2.2).trans (hr1 r (isBabaiSaved_ne_temps hr).2.2.2.2.2.2)
  by_cases hd0 : d = 0
  · subst hd0
    have heq : s2.getReg .x10 = s2.getReg .x14 := by rw [hx10_2, hx14_2eq]
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2)
        hpc2 heq (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc3) hpc3
        ((hr3 .x1).trans ((hsav2 .x1 (by decide)).trans hra)) hret
    refine ⟨sf, (GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo rf)).mono (by decide) (by decide),
      hpcf, MemOnlyIn.of_mem_eq (hmf.trans (hm3.trans hmem2)) _ _,
      fun r hr => (hrf r).trans ((hr3 r).trans (hsav2 r hr)),
      fun j => absurd j.isLt (Nat.not_lt_zero _),
      funext fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  · have hne : s2.getReg .x10 ≠ s2.getReg .x14 := by
      rw [hx10_2, hx14_2eq]; intro he
      have := congrArg BitVec.toNat he
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 hne
    let Inv : Nat → State → Prop := fun i st =>
      st.pc = (if i < d then pcAt (base + 3) else pcAt (base + 9)) ∧
      MemOnlyIn s st dstPtr (dstPtr + 8 * i) ∧
      (∀ j, j < i → rdW st (dstPtr + 8 * j) = BitVec.sshiftRight (rdW s (srcPtr + 8 * j)) shamt) ∧
      st.getReg .x10 = BitVec.ofNat 64 (srcPtr + 8 * i) ∧
      st.getReg .x11 = BitVec.ofNat 64 (dstPtr + 8 * i) ∧
      st.getReg .x13 = BitVec.ofNat 64 shamt ∧
      st.getReg .x14 = BitVec.ofNat 64 (srcPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
    obtain ⟨sm, rm, _, hInvm⟩ :=
      GuardedRunsLe.loop_up (regions := regions) (image := image) (Inv := Inv)
        (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
        (stStep := 6) (cyStep := 6) d (fun i st hi hI => by
          rcases hI with ⟨hpci, hmoi, hdone, hx10i, hx11i, hx13i, hx14i, hsavi⟩
          have hpc3i : st.pc = pcAt (base + 3) := by simpa only [hi, ↓reduceIte] using hpci
          have hsrcAddr : st.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (srcPtr + 8 * i) := by
            rw [sext12_zero, BitVec.add_zero, hx10i]
          obtain ⟨t1, rt1, hpct1, hmt1, hx5_1, hrt1⟩ :=
            step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3i)
              hpc3i hSrc hi hsrcAddr (by decide)
          have hsrc_orig : rdW st (srcPtr + 8 * i) = rdW s (srcPtr + 8 * i) := by
            refine hmoi (srcPtr + 8 * i) (by omega) ?_
            rcases hOverlap with rfl | hdisj | hdisj <;> omega
          obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
            step_sra_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct1) hpct1 (by decide)
          have hx5_val : t2.getReg .x5 = BitVec.sshiftRight (rdW s (srcPtr + 8 * i)) shamt := by
            rw [hx5_2, hx5_1, hsrc_orig, hrt1 .x13 (by decide), hx13i,
                bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hsh]
          have hdstAddr : t2.getReg .x11 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dstPtr + 8 * i) := by
            rw [sext12_zero, BitVec.add_zero, hrt2 .x11 (by decide), hrt1 .x11 (by decide), hx11i]
          obtain ⟨t3, rt3, hpct3, hrd3, hoth3, hrt3⟩ :=
            step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct2)
              hpct2 hDst hi hdstAddr
          obtain ⟨t4, rt4, hpct4, hmt4, hx10_4, hrt4⟩ :=
            step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct3)
              hpct3 (by decide) ((hrt3 .x10).trans ((hrt2 .x10 (by decide)).trans ((hrt1 .x10 (by decide)).trans hx10i))) (by decide)
          obtain ⟨t5, rt5, hpct5, hmt5, hx11_5, hrt5⟩ :=
            step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct4)
              hpct4 (by decide) ((hrt4 .x11 (by decide)).trans ((hrt3 .x11).trans ((hrt2 .x11 (by decide)).trans ((hrt1 .x11 (by decide)).trans hx11i)))) (by decide)
          have hx10_5eq : t5.getReg .x10 = BitVec.ofNat 64 (srcPtr + 8 * (i + 1)) := by
            rw [hrt5 .x10 (by decide), hx10_4, show srcPtr + 8 * i + 8 = srcPtr + 8 * (i + 1) by omega]
          have hx11_5eq : t5.getReg .x11 = BitVec.ofNat 64 (dstPtr + 8 * (i + 1)) := by
            rw [hx11_5, show dstPtr + 8 * i + 8 = dstPtr + 8 * (i + 1) by omega]
          have hx13_5eq : t5.getReg .x13 = BitVec.ofNat 64 shamt :=
            (hrt5 .x13 (by decide)).trans ((hrt4 .x13 (by decide)).trans ((hrt3 .x13).trans
              ((hrt2 .x13 (by decide)).trans ((hrt1 .x13 (by decide)).trans hx13i))))
          have hx14_5eq : t5.getReg .x14 = BitVec.ofNat 64 (srcPtr + 8 * d) :=
            (hrt5 .x14 (by decide)).trans ((hrt4 .x14 (by decide)).trans ((hrt3 .x14).trans
              ((hrt2 .x14 (by decide)).trans ((hrt1 .x14 (by decide)).trans hx14i))))
          have hmo_step : MemOnlyIn s t5 dstPtr (dstPtr + 8 * (i + 1)) := by
            intro a ha hdisj
            have h53 : rdW t5 a = rdW t3 a := by unfold rdW MachineState.getMem; rw [hmt5, hmt4]
            have h3st : rdW t3 a = rdW st a := by
              rw [hoth3 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmt2, hmt1]
            exact h53.trans (h3st.trans (hmoi a ha (by omega)))
          have hdone_step : ∀ j, j < i + 1 →
              rdW t5 (dstPtr + 8 * j) = BitVec.sshiftRight (rdW s (srcPtr + 8 * j)) shamt := by
            intro j hj
            have h53 : rdW t5 (dstPtr + 8 * j) = rdW t3 (dstPtr + 8 * j) := by
              unfold rdW MachineState.getMem; rw [hmt5, hmt4]
            rw [h53]
            by_cases hje : j = i
            · subst hje; rw [hrd3, hx5_val]
            · rw [hoth3 (dstPtr + 8 * j) (by omega) (by omega)]
              have : rdW t2 (dstPtr + 8 * j) = rdW st (dstPtr + 8 * j) := by
                unfold rdW MachineState.getMem; rw [hmt2, hmt1]
              rw [this]; exact hdone j (by omega)
          have hsav_step : ∀ r, IsBabaiSaved r → t5.getReg r = s.getReg r := fun r hr => by
            have hne := isBabaiSaved_ne_temps hr
            exact (hrt5 r hne.2.2.2.1).trans ((hrt4 r hne.2.2.1).trans ((hrt3 r).trans
              ((hrt2 r hne.1).trans ((hrt1 r hne.1).trans (hsavi r hr)))))
          have r15 := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5
          by_cases hnext : i + 1 < d
          · have hne' : t5.getReg .x10 ≠ t5.getReg .x14 := by
              rw [hx10_5eq, hx14_5eq]; intro he
              have := congrArg BitVec.toNat he
              rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
            obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
              step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct5)
                hpct5 hne' (pcAt_br base (by omega) (by decide) (by decide))
            refine ⟨t6, GuardedRunsLe.of_exact (r15.thenDo rt6), trivial, ?_,
              hmo_step.trans (MemOnlyIn.of_mem_eq hmt6 _ _),
              fun j hj => by
                have : rdW t6 (dstPtr + 8 * j) = rdW t5 (dstPtr + 8 * j) := by
                  unfold rdW MachineState.getMem; rw [hmt6]
                rw [this]; exact hdone_step j hj,
              (hrt6 .x10).trans hx10_5eq, (hrt6 .x11).trans hx11_5eq,
              (hrt6 .x13).trans hx13_5eq, (hrt6 .x14).trans hx14_5eq,
              fun r hr => (hrt6 r).trans (hsav_step r hr)⟩
            simp only [hnext, ↓reduceIte]; exact hpct6
          · have heq' : t5.getReg .x10 = t5.getReg .x14 := by
              rw [hx10_5eq, hx14_5eq, show i + 1 = d by omega]
            obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
              step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct5) hpct5 heq'
            refine ⟨t6, GuardedRunsLe.of_exact (r15.thenDo rt6), trivial, ?_,
              hmo_step.trans (MemOnlyIn.of_mem_eq hmt6 _ _),
              fun j hj => by
                have : rdW t6 (dstPtr + 8 * j) = rdW t5 (dstPtr + 8 * j) := by
                  unfold rdW MachineState.getMem; rw [hmt6]
                rw [this]; exact hdone_step j hj,
              (hrt6 .x10).trans hx10_5eq, (hrt6 .x11).trans hx11_5eq,
              (hrt6 .x13).trans hx13_5eq, (hrt6 .x14).trans hx14_5eq,
              fun r hr => (hrt6 r).trans (hsav_step r hr)⟩
            simp only [hnext, ↓reduceIte]; exact hpct6)
        ⟨by simp only [show 0 < d by omega, ↓reduceIte]; exact hpc3,
         MemOnlyIn.of_mem_eq (hm3.trans hmem2) _ _,
         fun _ hj => absurd hj (Nat.not_lt_zero _),
         (hr3 .x10).trans hx10_2, (hr3 .x11).trans hx11_2,
         (hr3 .x13).trans hx13_2, (hr3 .x14).trans hx14_2eq,
         fun r hr => (hr3 r).trans (hsav2 r hr)⟩
    rcases hInvm with ⟨hpcm, hmom, hdonem, _, _, _, _, hsavm⟩
    have hpc9 : sm.pc = pcAt (base + 9) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcm
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9
        ((hsavm .x1 (by decide)).trans hra) hret
    have hwords : ∀ j : Fin d, rdW sf (dstPtr + 8 * j.val) =
        BitVec.sshiftRight (rdW s (srcPtr + 8 * j.val)) shamt := fun j => by
      have : rdW sf (dstPtr + 8 * j.val) = rdW sm (dstPtr + 8 * j.val) := by
        unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hdonem j.val j.isLt
    refine ⟨sf, (((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rm).thenDo
        (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
      hpcf, hmom.trans (MemOnlyIn.of_mem_eq hmf _ _),
      fun r hr => (hrf r).trans (hsavm r hr), hwords, ?_⟩
    funext j; unfold readIntVec; rw [hwords j, bv64_sshiftRight_toInt]

/-- Exact specification of `vecLShiftCode` (works for BOTH disjoint AND in-place `dstPtr = srcPtr`):
Runs in `≤ 6 * d + 4` steps/cycles, modifies ONLY `[dstPtr, dstPtr + 8 * d)`, preserves `IsBabaiSaved`,
and shifts every coordinate left by `shamt` bits! -/
theorem vecLShift_spec {regions : MemoryRegions} {image : Image}
    {base srcPtr dstPtr d shamt ret : Nat} {s : State}
    (hslice : SliceAt image base vecLShiftCode)
    (hSrc : BufOk regions image srcPtr d false)
    (hDst : BufOk regions image dstPtr d true)
    (hsrcEnd : srcPtr + 8 * d < 2 ^ 64)
    (hOverlap : dstPtr = srcPtr ∨ dstPtr + 8 * d ≤ srcPtr ∨ srcPtr + 8 * d ≤ dstPtr)
    (hd : d < 2 ^ 61) (hsh : shamt < 64) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 srcPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 dstPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 d)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 shamt) :
    ∃ sf : State, GuardedRunsLe regions image s sf (6 * d + 4) (6 * d + 4) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf dstPtr (dstPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (∀ j : Fin d, rdW sf (dstPtr + 8 * j.val) = (rdW s (srcPtr + 8 * j.val)) <<< shamt) := by
  have hSrc64 := hSrc.lt_pow64
  have hDst64 := hDst.lt_pow64
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hx14_2eq : s2.getReg .x14 = BitVec.ofNat 64 (srcPtr + 8 * d) := by
    rw [hx14_2, hr1 .x10 (by decide), hx10, hx14_1, hx12, slli3_eq_mul8 hd, bv64_add]
  have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 (srcPtr + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact (hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)
  have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 (dstPtr + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact (hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)
  have hx13_2 : s2.getReg .x13 = BitVec.ofNat 64 shamt :=
    (hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)
  have hmem2 : s2.mem = s.mem := hm2.trans hm1
  have hsav2 : ∀ r, IsBabaiSaved r → s2.getReg r = s.getReg r := fun r hr =>
    (hr2 r (isBabaiSaved_ne_temps hr).2.2.2.2.2.2).trans (hr1 r (isBabaiSaved_ne_temps hr).2.2.2.2.2.2)
  by_cases hd0 : d = 0
  · subst hd0
    have heq : s2.getReg .x10 = s2.getReg .x14 := by rw [hx10_2, hx14_2eq]
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2)
        hpc2 heq (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc3) hpc3
        ((hr3 .x1).trans ((hsav2 .x1 (by decide)).trans hra)) hret
    refine ⟨sf, (GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo rf)).mono (by decide) (by decide),
      hpcf, MemOnlyIn.of_mem_eq (hmf.trans (hm3.trans hmem2)) _ _,
      fun r hr => (hrf r).trans ((hr3 r).trans (hsav2 r hr)),
      fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  · have hne : s2.getReg .x10 ≠ s2.getReg .x14 := by
      rw [hx10_2, hx14_2eq]; intro he
      have := congrArg BitVec.toNat he
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 hne
    let Inv : Nat → State → Prop := fun i st =>
      st.pc = (if i < d then pcAt (base + 3) else pcAt (base + 9)) ∧
      MemOnlyIn s st dstPtr (dstPtr + 8 * i) ∧
      (∀ j, j < i → rdW st (dstPtr + 8 * j) = (rdW s (srcPtr + 8 * j)) <<< shamt) ∧
      st.getReg .x10 = BitVec.ofNat 64 (srcPtr + 8 * i) ∧
      st.getReg .x11 = BitVec.ofNat 64 (dstPtr + 8 * i) ∧
      st.getReg .x13 = BitVec.ofNat 64 shamt ∧
      st.getReg .x14 = BitVec.ofNat 64 (srcPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
    obtain ⟨sm, rm, _, hInvm⟩ :=
      GuardedRunsLe.loop_up (regions := regions) (image := image) (Inv := Inv)
        (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
        (stStep := 6) (cyStep := 6) d (fun i st hi hI => by
          rcases hI with ⟨hpci, hmoi, hdone, hx10i, hx11i, hx13i, hx14i, hsavi⟩
          have hpc3i : st.pc = pcAt (base + 3) := by simpa only [hi, ↓reduceIte] using hpci
          have hsrcAddr : st.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (srcPtr + 8 * i) := by
            rw [sext12_zero, BitVec.add_zero, hx10i]
          obtain ⟨t1, rt1, hpct1, hmt1, hx5_1, hrt1⟩ :=
            step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3i)
              hpc3i hSrc hi hsrcAddr (by decide)
          have hsrc_orig : rdW st (srcPtr + 8 * i) = rdW s (srcPtr + 8 * i) := by
            refine hmoi (srcPtr + 8 * i) (by omega) ?_
            rcases hOverlap with rfl | hdisj | hdisj <;> omega
          obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
            step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct1) hpct1 (by decide)
          have hx5_val : t2.getReg .x5 = (rdW s (srcPtr + 8 * i)) <<< shamt := by
            rw [hx5_2, hx5_1, hsrc_orig, hrt1 .x13 (by decide), hx13i,
                bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hsh]
          have hdstAddr : t2.getReg .x11 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dstPtr + 8 * i) := by
            rw [sext12_zero, BitVec.add_zero, hrt2 .x11 (by decide), hrt1 .x11 (by decide), hx11i]
          obtain ⟨t3, rt3, hpct3, hrd3, hoth3, hrt3⟩ :=
            step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct2)
              hpct2 hDst hi hdstAddr
          obtain ⟨t4, rt4, hpct4, hmt4, hx10_4, hrt4⟩ :=
            step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct3)
              hpct3 (by decide) ((hrt3 .x10).trans ((hrt2 .x10 (by decide)).trans ((hrt1 .x10 (by decide)).trans hx10i))) (by decide)
          obtain ⟨t5, rt5, hpct5, hmt5, hx11_5, hrt5⟩ :=
            step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct4)
              hpct4 (by decide) ((hrt4 .x11 (by decide)).trans ((hrt3 .x11).trans ((hrt2 .x11 (by decide)).trans ((hrt1 .x11 (by decide)).trans hx11i)))) (by decide)
          have hx10_5eq : t5.getReg .x10 = BitVec.ofNat 64 (srcPtr + 8 * (i + 1)) := by
            rw [hrt5 .x10 (by decide), hx10_4, show srcPtr + 8 * i + 8 = srcPtr + 8 * (i + 1) by omega]
          have hx11_5eq : t5.getReg .x11 = BitVec.ofNat 64 (dstPtr + 8 * (i + 1)) := by
            rw [hx11_5, show dstPtr + 8 * i + 8 = dstPtr + 8 * (i + 1) by omega]
          have hx13_5eq : t5.getReg .x13 = BitVec.ofNat 64 shamt :=
            (hrt5 .x13 (by decide)).trans ((hrt4 .x13 (by decide)).trans ((hrt3 .x13).trans
              ((hrt2 .x13 (by decide)).trans ((hrt1 .x13 (by decide)).trans hx13i))))
          have hx14_5eq : t5.getReg .x14 = BitVec.ofNat 64 (srcPtr + 8 * d) :=
            (hrt5 .x14 (by decide)).trans ((hrt4 .x14 (by decide)).trans ((hrt3 .x14).trans
              ((hrt2 .x14 (by decide)).trans ((hrt1 .x14 (by decide)).trans hx14i))))
          have hmo_step : MemOnlyIn s t5 dstPtr (dstPtr + 8 * (i + 1)) := by
            intro a ha hdisj
            have h53 : rdW t5 a = rdW t3 a := by unfold rdW MachineState.getMem; rw [hmt5, hmt4]
            have h3st : rdW t3 a = rdW st a := by
              rw [hoth3 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmt2, hmt1]
            exact h53.trans (h3st.trans (hmoi a ha (by omega)))
          have hdone_step : ∀ j, j < i + 1 →
              rdW t5 (dstPtr + 8 * j) = (rdW s (srcPtr + 8 * j)) <<< shamt := by
            intro j hj
            have h53 : rdW t5 (dstPtr + 8 * j) = rdW t3 (dstPtr + 8 * j) := by
              unfold rdW MachineState.getMem; rw [hmt5, hmt4]
            rw [h53]
            by_cases hje : j = i
            · subst hje; rw [hrd3, hx5_val]
            · rw [hoth3 (dstPtr + 8 * j) (by omega) (by omega)]
              have : rdW t2 (dstPtr + 8 * j) = rdW st (dstPtr + 8 * j) := by
                unfold rdW MachineState.getMem; rw [hmt2, hmt1]
              rw [this]; exact hdone j (by omega)
          have hsav_step : ∀ r, IsBabaiSaved r → t5.getReg r = s.getReg r := fun r hr => by
            have hne := isBabaiSaved_ne_temps hr
            exact (hrt5 r hne.2.2.2.1).trans ((hrt4 r hne.2.2.1).trans ((hrt3 r).trans
              ((hrt2 r hne.1).trans ((hrt1 r hne.1).trans (hsavi r hr)))))
          have r15 := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5
          by_cases hnext : i + 1 < d
          · have hne' : t5.getReg .x10 ≠ t5.getReg .x14 := by
              rw [hx10_5eq, hx14_5eq]; intro he
              have := congrArg BitVec.toNat he
              rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
            obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
              step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct5)
                hpct5 hne' (pcAt_br base (by omega) (by decide) (by decide))
            refine ⟨t6, GuardedRunsLe.of_exact (r15.thenDo rt6), trivial, ?_,
              hmo_step.trans (MemOnlyIn.of_mem_eq hmt6 _ _),
              fun j hj => by
                have : rdW t6 (dstPtr + 8 * j) = rdW t5 (dstPtr + 8 * j) := by
                  unfold rdW MachineState.getMem; rw [hmt6]
                rw [this]; exact hdone_step j hj,
              (hrt6 .x10).trans hx10_5eq, (hrt6 .x11).trans hx11_5eq,
              (hrt6 .x13).trans hx13_5eq, (hrt6 .x14).trans hx14_5eq,
              fun r hr => (hrt6 r).trans (hsav_step r hr)⟩
            simp only [hnext, ↓reduceIte]; exact hpct6
          · have heq' : t5.getReg .x10 = t5.getReg .x14 := by
              rw [hx10_5eq, hx14_5eq, show i + 1 = d by omega]
            obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
              step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct5) hpct5 heq'
            refine ⟨t6, GuardedRunsLe.of_exact (r15.thenDo rt6), trivial, ?_,
              hmo_step.trans (MemOnlyIn.of_mem_eq hmt6 _ _),
              fun j hj => by
                have : rdW t6 (dstPtr + 8 * j) = rdW t5 (dstPtr + 8 * j) := by
                  unfold rdW MachineState.getMem; rw [hmt6]
                rw [this]; exact hdone_step j hj,
              (hrt6 .x10).trans hx10_5eq, (hrt6 .x11).trans hx11_5eq,
              (hrt6 .x13).trans hx13_5eq, (hrt6 .x14).trans hx14_5eq,
              fun r hr => (hrt6 r).trans (hsav_step r hr)⟩
            simp only [hnext, ↓reduceIte]; exact hpct6)
        ⟨by simp only [show 0 < d by omega, ↓reduceIte]; exact hpc3,
         MemOnlyIn.of_mem_eq (hm3.trans hmem2) _ _,
         fun _ hj => absurd hj (Nat.not_lt_zero _),
         (hr3 .x10).trans hx10_2, (hr3 .x11).trans hx11_2,
         (hr3 .x13).trans hx13_2, (hr3 .x14).trans hx14_2eq,
         fun r hr => (hr3 r).trans (hsav2 r hr)⟩
    rcases hInvm with ⟨hpcm, hmom, hdonem, _, _, _, _, hsavm⟩
    have hpc9 : sm.pc = pcAt (base + 9) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcm
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9
        ((hsavm .x1 (by decide)).trans hra) hret
    refine ⟨sf, (((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rm).thenDo
        (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
      hpcf, hmom.trans (MemOnlyIn.of_mem_eq hmf _ _),
      fun r hr => (hrf r).trans (hsavm r hr), fun j => ?_⟩
    have : rdW sf (dstPtr + 8 * j.val) = rdW sm (dstPtr + 8 * j.val) := by
      unfold rdW MachineState.getMem; rw [hmf]
    rw [this]; exact hdonem j.val j.isLt

/-- Exact signed-integer consequence of `vecLShift_spec` when `v_j * 2^shamt ∈ [-2^63, 2^63)`. -/
theorem readIntVec_of_vecLShift {s sf : State} {srcPtr dstPtr d shamt : Nat}
    (hsh : shamt < 64)
    (hwords : ∀ j : Fin d, rdW sf (dstPtr + 8 * j.val) = (rdW s (srcPtr + 8 * j.val)) <<< shamt)
    (hfit : ∀ j : Fin d,
      -(2 ^ 63 : Int) ≤ readIntVec s srcPtr d j * (2 ^ shamt : Int) ∧
      readIntVec s srcPtr d j * (2 ^ shamt : Int) < (2 ^ 63 : Int)) :
    readIntVec sf dstPtr d = fun j => readIntVec s srcPtr d j * (2 ^ shamt : Int) := by
  funext j
  unfold readIntVec at hfit ⊢
  rw [hwords j]
  exact bv64_sll_toInt hsh (hfit j).1 (hfit j).2

end Submission.Tower
