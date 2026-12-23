import Submission.W4Math.W4PolyBridge
import Submission.W4Math.W4StrassenCertCheck
import Submission.W4Math.W4BabaiSoundness

/-!
# Wave-4 `HasW4SlideCleanD` Polytope Builder & Master Certificate Soundness

Connects:
1. `HasW4SlideCleanD B β b1` — the exact fixed-point invariant produced by `blkW4_slide`.
2. `buildCleanDConstraints k m β b1 prefixSlackRhs d0Rhs` — computable constraint array +
   `buildCleanDConstraints_satisfied`.
3. `greedyP_coord_bound` and `greedyE_coord_bound` — exact 1D-to-mD bounds bridging the 16-bit
   fixed-point `log2_16` greedy loops in `blkW4_prep` directly to `psiG` and `psiH`.
4. `W4PrefixCert` + `checkW4PrefixCert` + `checkW4PrefixCert_sound` — complete verified reduction
   from `HasW4SlideCleanD` + certified Strassen/Concave intervals to `‖b_0‖` or collision `‖v‖ ≤ T · det(Λ_m)^{1/m}`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace HermiteSVP.W4.CleanD

open scoped BigOperators
open HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3MathBridge HermiteSVP.Bkz.W3Coroutine
open HermiteSVP.W4.BabaiSoundness HermiteSVP.W4.FarkasVerifier
open HermiteSVP.W4.PolyBridge HermiteSVP.W4.StrassenCertCheck

private theorem dualClean99_congr {k : Nat} {B : Hex.Matrix Int k k}
    {a₁ a₂ b₁ b₂ : Nat} {hb₁ : b₁ ≤ k} {hb₂ : b₂ ≤ k}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h : DualClean99 B a₁ b₁ hb₁) :
    DualClean99 B a₂ b₂ hb₂ := by
  subst ha; subst hb; exact h

/-! ## Section 1: `HasW4SlideCleanD` & `buildCleanDConstraints` -/

/-- Exact fixed-point invariant produced by Wave-4 `blkW4_slide`. -/
structure HasW4SlideCleanD {k : Nat} (B : Hex.Matrix Int k k) (β b1 : Nat) : Prop where
  hb1_pos : 1 ≤ b1
  hβ_ge : 2 ≤ β
  hβ_le : β ≤ 96
  ind : B.independent
  lll : Hex.isLLLReduced B (99 / 100) (1 / 2)
  primal_blocks : ∀ q, q * β + 1 < k →
    PrimalClean99 B (q * β) (min ((q + 1) * β) k)
  dual_blocks : ∀ q, (q + 1) * β + 1 ≤ k →
    DualClean99 B (q * β + 1) (min ((q + 1) * β + 1) k) (Nat.min_le_right _ _)
  dual_clean : ∀ q, (q + 1) * β + 1 ≤ k → q * β + 1 + b1 < min ((q + 1) * β + 1) k →
    W3FrameClean B 1 (q * β + 1) (min ((q + 1) * β + 1) k) b1 hb1_pos (Nat.min_le_right _ _)

def natRangeIncl (a b : Nat) : List Nat :=
  if a ≤ b then (List.range (b - a + 1)).map (fun i => a + i) else []

theorem mem_natRangeIncl {a b x : Nat} (hx : x ∈ natRangeIncl a b) : a ≤ x ∧ x ≤ b := by
  unfold natRangeIncl at hx
  split_ifs at hx with hle
  · simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩; omega
  · simp at hx

def natRangeStride (a hi step : Nat) : List Nat :=
  if a < hi ∧ 0 < step then
    (List.range ((hi - 1 - a) / step + 1)).map (fun i => a + i * step)
  else []

theorem mem_natRangeStride {a hi step x : Nat} (hx : x ∈ natRangeStride a hi step) :
    a ≤ x ∧ x < hi := by
  unfold natRangeStride at hx
  split_ifs at hx with h
  · simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hlt, rfl⟩
    have h1 : i ≤ (hi - 1 - a) / step := by omega
    have h2 : i * step ≤ ((hi - 1 - a) / step) * step := Nat.mul_le_mul_right step h1
    have h3 : ((hi - 1 - a) / step) * step ≤ hi - 1 - a := Nat.div_mul_le_self (hi - 1 - a) step
    omega
  · simp at hx

def lllConstraintsList (m : Nat) : List W4Constraint :=
  (List.range (m - 1)).map (fun j => W4Constraint.lllStep j W4_LLL_RHS)

def prefixLBConstraintsList (m : Nat) (prefixSlackRhs : Int) : List W4Constraint :=
  (natRangeIncl 1 (m - 1)).map (fun r => W4Constraint.prefixLBSlack r prefixSlackRhs)

def primalConstraintsList (m β : Nat) : List W4Constraint :=
  if β < 2 then [] else
  (List.range ((m + β) / β)).flatMap fun q =>
    let base := q * β
    let stop := min ((q + 1) * β) m
    if base + 1 < stop then
      (natRangeIncl (base + 2) stop).map fun c =>
        W4Constraint.primalBlk base (c - base) (w4BlockRhs (c - base))
    else []

def dualConstraintsList (k m β b1 : Nat) : List W4Constraint :=
  if β < 2 then [] else
  (List.range ((k + β) / β)).flatMap fun q =>
    let base := q * β + 1
    let stop := min ((q + 1) * β + 1) k
    if (q + 1) * β + 1 ≤ k ∧ base + 1 < stop ∧ stop ≤ m then
      let subDuals := (natRangeIncl base (stop - 2)).map fun c =>
        W4Constraint.dualBlk (stop - 1) (stop - c) (w4BlockRhs (stop - c))
      let frameCs :=
        if base + b1 < stop then
          let lo := stop - min (2 * b1 - 1) (stop - base)
          let hiD := stop - b1 + 1
          let midDual :=
            if lo + 2 ≤ hiD ∧ hiD - lo ≤ 96 then
              [W4Constraint.dualBlk (hiD - 1) (hiD - lo) (w4BlockRhs (hiD - lo))]
            else []
          let intPrimals := (natRangeIncl 2 (stop - base - 1)).flatMap fun u =>
            let a := stop - 1 - u
            let hi := stop - (if u ≤ b1 then 1 else b1)
            let mainP :=
              if a + 2 ≤ hi ∧ hi - a ≤ 96 then
                [W4Constraint.primalBlk a (hi - a) (w4BlockRhs (hi - a))]
              else []
            let subP :=
              if u ≤ b1 then
                (natRangeStride (a + 2) hi 4).filterMap fun c =>
                  if c - a ≤ 96 then
                    some (W4Constraint.primalBlk a (c - a) (w4BlockRhs (c - a)))
                  else none
              else []
            mainP ++ subP
          midDual ++ intPrimals
        else []
      subDuals ++ frameCs
    else []

def buildCleanDConstraints (k m β b1 : Nat) (prefixSlackRhs d0Rhs : Int) : Array W4Constraint :=
  (lllConstraintsList m ++
   prefixLBConstraintsList m prefixSlackRhs ++
   primalConstraintsList m β ++
   dualConstraintsList k m β b1 ++
   [W4Constraint.d0Lower d0Rhs]).toArray

theorem buildCleanDConstraints_satisfied {k m β b1 : Nat} {B : Hex.Matrix Int k k}
    (hclean : HasW4SlideCleanD B β b1) (hm0 : 0 < m) (hm : m ≤ k)
    {prefixSlackRhs d0Rhs : Int}
    (hpref : ∀ r : Nat, (hr : r ≤ m) →
      ((r : ℝ) / (m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) ≤
      (prefixSlackRhs : ℝ) / (W4_SCALE : ℝ))
    {T : ℝ} (hT : 0 < T)
    (hd0Rhs : (d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T)
    (hb0 : T ^ 2 * (Hex.GramSchmidt.Int.gramDet B m hm : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ gsoNormR B 0) :
    ∀ c ∈ (buildCleanDConstraints k m β b1 prefixSlackRhs d0Rhs).toList,
      c.satisfied (W4_SCALE : ℝ) (dVec B m hm) := by
  intro c hc
  unfold buildCleanDConstraints at hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with ((((hc | hc) | hc) | hc) | rfl)
  · unfold lllConstraintsList at hc
    simp only [List.mem_map, List.mem_range] at hc
    rcases hc with ⟨j, hj, rfl⟩
    exact w4_lllStep_satisfied B hclean.ind hclean.lll hm (by omega)
  · unfold prefixLBConstraintsList at hc
    simp only [List.mem_map] at hc
    rcases hc with ⟨r, hr, rfl⟩
    have hr' := mem_natRangeIncl hr
    exact w4_prefixLBSlack_satisfied B hclean.ind hm (by omega) (hpref r (by omega))
  · unfold primalConstraintsList at hc
    have hβ2 : ¬ β < 2 := by have := hclean.hβ_ge; omega
    rw [ite_eq_right hβ2] at hc
    simp only [List.mem_flatMap, List.mem_range] at hc
    rcases hc with ⟨q, _, hq⟩
    split_ifs at hq with hlt
    · simp only [List.mem_map] at hq
      rcases hq with ⟨cEnd, hcEnd, rfl⟩
      have hcr := mem_natRangeIncl hcEnd
      have hq_k : q * β + 1 < k := by omega
      have hmul_add : q * β + β = (q + 1) * β := by ring
      have hL2 : 2 ≤ cEnd - q * β := by omega
      have hL96 : cEnd - q * β ≤ 96 := by have := hclean.hβ_le; omega
      have hpc : PrimalClean99 B (q * β) (q * β + (cEnd - q * β)) := by
        rw [show q * β + (cEnd - q * β) = cEnd by omega]
        exact primalClean99_subblock B (by omega) (by omega) (by omega) (hclean.primal_blocks q hq_k)
      exact w4_primalBlk_satisfied B hclean.ind hm hL2 hL96 (by omega) hpc
    · simp at hq
  · unfold dualConstraintsList at hc
    have hβ2 : ¬ β < 2 := by have := hclean.hβ_ge; omega
    rw [ite_eq_right hβ2] at hc
    simp only [List.mem_flatMap, List.mem_range] at hc
    rcases hc with ⟨q, _, hq⟩
    set base := q * β + 1
    set stop := min ((q + 1) * β + 1) k
    by_cases hcond : (q + 1) * β + 1 ≤ k ∧ base + 1 < stop ∧ stop ≤ m
    · rw [ite_eq_left hcond] at hq
      rcases hcond with ⟨hq_full, hlt, hstop_m⟩
      have hmul_add : q * β + β = (q + 1) * β := by ring
      simp only [List.mem_append] at hq
      rcases hq with hsub | hfr
      · simp only [List.mem_map] at hsub
        rcases hsub with ⟨cStart, hcStart, rfl⟩
        have hcr := mem_natRangeIncl hcStart
        have hL2 : 2 ≤ stop - cStart := by omega
        have hL96 : stop - cStart ≤ 96 := by have := hclean.hβ_le; omega
        have hsubD : DualClean99 B cStart stop (Nat.min_le_right _ _) :=
          dualClean99_subblock B hclean.ind (by omega) (by omega) (Nat.min_le_right _ _) (hclean.dual_blocks q hq_full)
        have hdc : DualClean99 B (stop - 1 + 1 - (stop - cStart)) (stop - 1 + 1) (by omega) :=
          dualClean99_congr (by omega) (by omega) hsubD
        exact w4_dualBlk_satisfied B hclean.ind hm hL2 hL96 (by omega) (by omega) hdc
      · by_cases hb1_lt : base + b1 < stop
        · rw [ite_eq_left hb1_lt] at hfr
          have hfc := hclean.dual_clean q hq_full hb1_lt
          unfold W3FrameClean at hfc
          simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hfc
          rcases hfc with ⟨_, hmidD, hintP⟩
          simp only [List.mem_append] at hfr
          rcases hfr with hmd | hip
          · set lo := stop - min (2 * b1 - 1) (stop - base)
            set hiD := stop - b1 + 1
            by_cases hmd_ok : lo + 2 ≤ hiD ∧ hiD - lo ≤ 96
            · rw [ite_eq_left hmd_ok] at hmd
              simp only [List.mem_singleton] at hmd
              subst hmd
              rcases hmd_ok with ⟨hlo2, hlo96⟩
              have hb1_1 := hclean.hb1_pos
              have hmd_raw := hmidD (by omega)
              have hdc : DualClean99 B (hiD - 1 + 1 - (hiD - lo)) (hiD - 1 + 1) (by omega) :=
                dualClean99_congr (by omega) (by omega) hmd_raw
              exact w4_dualBlk_satisfied B hclean.ind hm (by omega) hlo96 (by omega) (by omega) hdc
            · rw [ite_eq_right hmd_ok] at hmd; simp at hmd
          · simp only [List.mem_flatMap] at hip
            rcases hip with ⟨u, hu, huC⟩
            have hur := mem_natRangeIncl hu
            have hpu := hintP u hur.1 (by omega)
            set a := stop - 1 - u
            set hi := stop - (if u ≤ b1 then 1 else b1)
            simp only [List.mem_append] at huC
            rcases huC with hmp | hsp
            · by_cases hmp_ok : a + 2 ≤ hi ∧ hi - a ≤ 96
              · rw [ite_eq_left hmp_ok] at hmp
                simp only [List.mem_singleton] at hmp
                subst hmp
                rcases hmp_ok with ⟨ha2, ha96⟩
                have hpc : PrimalClean99 B a (a + (hi - a)) := by
                  rw [show a + (hi - a) = hi by omega]; exact hpu
                exact w4_primalBlk_satisfied B hclean.ind hm (by omega) ha96 (by omega) hpc
              · rw [ite_eq_right hmp_ok] at hmp; simp at hmp
            · by_cases hu_le : u ≤ b1
              · rw [ite_eq_left hu_le] at hsp
                simp only [List.mem_filterMap] at hsp
                rcases hsp with ⟨cEnd, hcEnd, hsome⟩
                have hcr := mem_natRangeStride hcEnd
                by_cases h96 : cEnd - a ≤ 96
                · rw [ite_eq_left h96] at hsome
                  injection hsome with hc_eq; subst hc_eq
                  have hpc : PrimalClean99 B a (a + (cEnd - a)) := by
                    rw [show a + (cEnd - a) = cEnd by omega]
                    exact primalClean99_subblock B (by omega) (by omega) (by omega) hpu
                  exact w4_primalBlk_satisfied B hclean.ind hm (by omega) h96 (by omega) hpc
                · rw [ite_eq_right h96] at hsome; cases hsome
              · rw [ite_eq_right hu_le] at hsp; simp at hsp
        · rw [ite_eq_right hb1_lt] at hfr; simp at hfr
    · rw [ite_eq_right hcond] at hq; simp at hq
  · exact w4_d0Lower_satisfied B hclean.ind hm0 hm hT hd0Rhs hb0

/-! ## Section 2: `psiG` Monotonicity & Fixed-Point Greedy `(p_i, e_i)` Lagrangian Bounds -/

/-- `psiG t d / t^2` is antitone (non-increasing) in `t > 0`. -/
theorem psiG_div_sq_antitone {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) (d : ℝ) :
    psiG t₂ d / t₂ ^ 2 ≤ psiG t₁ d / t₁ ^ 2 := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log t₁ ≤ Real.log t₂ := Real.log_le_log ht₁ h12
  have hrew : ∀ (t : ℝ), 0 < t →
      psiG t d / t ^ 2 =
        if d - 2 * Real.log t ≤ 0 then Real.exp (d - 2 * Real.log t)
        else 1 + (3 / 4 : ℝ) * (d - 2 * Real.log t) / (2 * Real.log 2) := by
    intro t ht
    unfold psiG
    have ht2_ne : t ^ 2 ≠ 0 := (pow_pos ht 2).ne'
    have hcond : (d ≤ 2 * Real.log t) ↔ (d - 2 * Real.log t ≤ 0) := by constructor <;> intro h <;> linarith
    by_cases hd : d ≤ 2 * Real.log t
    · rw [ite_eq_left hd, ite_eq_left (hcond.mp hd), Real.exp_sub]
      congr 1
      rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (pow_pos ht 2)]
    · rw [ite_eq_right hd, ite_eq_right (fun h => hd (hcond.mpr h))]
      field_simp [ht2_ne]
  rw [hrew t₁ ht₁, hrew t₂ ht₂]
  set u₁ := d - 2 * Real.log t₁
  set u₂ := d - 2 * Real.log t₂
  have hu21 : u₂ ≤ u₁ := by simp only [u₁, u₂]; linarith
  by_cases h1 : u₁ ≤ 0
  · have h2 : u₂ ≤ 0 := le_trans hu21 h1
    rw [ite_eq_left h1, ite_eq_left h2]
    exact Real.exp_le_exp.mpr hu21
  · rw [ite_eq_right h1]
    by_cases h2 : u₂ ≤ 0
    · rw [ite_eq_left h2]
      have hexp1 : Real.exp u₂ ≤ 1 := Real.exp_le_one_iff.mpr h2
      have hpos1 : 0 ≤ (3 / 4 : ℝ) * u₁ / (2 * Real.log 2) := by
        have : 0 < u₁ := lt_of_not_ge h1; positivity
      linarith
    · rw [ite_eq_right h2]
      have hdiv : (3 / 4 : ℝ) * u₂ / (2 * Real.log 2) ≤ (3 / 4 : ℝ) * u₁ / (2 * Real.log 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith

theorem rpow_four_neg_add_three_fourths_le_slack {f ε : ℝ} (hε : 0 ≤ ε)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 + ε) :
    (4 : ℝ) ^ (-f) + (3 / 4 : ℝ) * f ≤ 1 + (3 / 4 : ℝ) * ε := by
  by_cases h1 : f ≤ 1
  · linarith [rpow_four_neg_add_three_fourths_le_one hf0 h1]
  · have h1f : (1 : ℝ) ≤ f := le_of_not_ge h1
    have hpow : (4 : ℝ) ^ (-f) ≤ (4 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4m1 : (4 : ℝ) ^ (-1 : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [h4m1] at hpow
    linarith

private theorem four_rpow_le_one_add_two_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    (4 : ℝ) ^ ε ≤ 1 + 2 * ε := by
  have h1 : (1 - 4 * ε) + 4 * ε = 1 := by ring
  have hcomb := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ((1 / 4 : ℝ) * Real.log 4))
    (by linarith) (by linarith) h1
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hcomb
  have h4e : (4 : ℝ) ^ ε = Real.exp (4 * ε * ((1 / 4 : ℝ) * Real.log 4)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]; congr 1; ring
  have h4q : Real.exp ((1 / 4 : ℝ) * Real.log 4) ≤ 3 / 2 := by
    have hsq : Real.exp ((1 / 4 : ℝ) * Real.log 4) ^ 4 = 4 := by
      rw [← Real.exp_nat_mul]
      have : ((4 : ℕ) : ℝ) * ((1 / 4 : ℝ) * Real.log 4) = Real.log 4 := by push_cast; ring
      rw [this, Real.exp_log (by norm_num)]
    have hpos : 0 ≤ Real.exp ((1 / 4 : ℝ) * Real.log 4) := (Real.exp_pos _).le
    by_contra hgt
    push Not at hgt
    have : (3 / 2 : ℝ) ^ 4 < Real.exp ((1 / 4 : ℝ) * Real.log 4) ^ 4 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    rw [hsq] at this; norm_num at this
  rw [h4e]
  nlinarith

/-- **Approximate-Water-Level 1D Quantization Bound (`1 + 2 * ε`)**:
For ANY `t > 0`, `ε ∈ [0, 1/4]`, `d : ℝ`, `p : Nat`:
- if `d - 2 * p * log 2 ≤ 2 * log t`, and
- if `0 < p → 2 * log t - 2 * ε * log 2 ≤ d - 2 * (p - 1) * log 2`,
then `exp(d) / 4^p + (3/4) * t^2 * p ≤ (1 + 2 * ε) * psiG t d`! -/
theorem greedyP_coord_bound {t ε : ℝ} (ht : 0 < t) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (d : ℝ) (p : Nat)
    (hhi : d - 2 * (p : ℝ) * Real.log 2 ≤ 2 * Real.log t)
    (hlo : 0 < p → 2 * Real.log t - 2 * ε * Real.log 2 ≤ d - 2 * ((p : ℝ) - 1) * Real.log 2) :
    Real.exp d / (4 : ℝ) ^ p + (3 / 4 : ℝ) * t ^ 2 * (p : ℝ) ≤ (1 + 2 * ε) * psiG t d := by
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ht2_pos : 0 < t ^ 2 := pow_pos ht 2
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, add_zero]
    have hd : d ≤ 2 * Real.log t := by simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hhi; linarith
    have hpsi : psiG t d = Real.exp d := by unfold psiG; exact ite_eq_left hd
    rw [hpsi]
    nlinarith [Real.exp_pos d]
  · have hlo' := hlo hp
    set x : ℝ := (d - 2 * Real.log t) / (2 * Real.log 2)
    set f : ℝ := (p : ℝ) - x
    have hf0 : 0 ≤ f := by
      simp only [f, x]
      rw [sub_nonneg, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
      linarith
    have hf1 : f ≤ 1 + ε := by
      simp only [f, x]
      have hdiv : ((p : ℝ) - 1 - ε) ≤ (d - 2 * Real.log t) / (2 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]; linarith
      linarith
    have hexp_eq : Real.exp d / (4 : ℝ) ^ p = t ^ 2 * (4 : ℝ) ^ (-f) := by
      rw [show ((4 : ℝ) ^ p) = (4 : ℝ) ^ (p : ℝ) from (Real.rpow_natCast 4 p).symm,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
          ← Real.exp_sub]
      have ht2 : t ^ 2 = Real.exp (2 * Real.log t) := by
        rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log ht2_pos]
      rw [ht2, ← Real.exp_add]
      congr 1
      have hln4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hdx : d - 2 * Real.log t = x * (2 * Real.log 2) := by
        simp only [x]; field_simp [hln2.ne']
      simp only [f]; rw [hln4]; linarith
    have hch := rpow_four_neg_add_three_fourths_le_slack hε0 hf0 hf1
    have hmul := mul_le_mul_of_nonneg_left hch ht2_pos.le
    have hbase : Real.exp d / (4 : ℝ) ^ p + (3 / 4 : ℝ) * t ^ 2 * (p : ℝ) ≤
        t ^ 2 * (1 + (3 / 4 : ℝ) * ε + (3 / 4 : ℝ) * x) := by
      rw [hexp_eq]
      have hp_eq : (p : ℝ) = f + x := by simp only [f]; ring
      rw [hp_eq]; nlinarith
    by_cases hd : d ≤ 2 * Real.log t
    · have hx0 : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hp1_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hx_lo : -ε ≤ x := by linarith
      have hpsi : psiG t d = Real.exp d := by unfold psiG; exact ite_eq_left hd
      rw [hpsi]
      -- `t^2 / exp(d) = 4^(-x) ≤ 4^ε ≤ 1 + 2*ε`, AND since `p ≥ 1, x ≤ 0`, `p = 1` (because `f = p - x ≤ 1 + ε < 2`)!
      -- Even simpler directly from `hbase`:
      -- `1 + (3/4)*ε + (3/4)*x ≤ 1 + (3/4)*ε`? Wait: we need `t^2 * (1 + (3/4)*ε + (3/4)*x) ≤ (1 + 2*ε) * exp(d)`.
      -- Since `x ≥ -ε` and `x ≤ 0`, `exp(d) = t^2 * 4^x`, so divide by `t^2 > 0`:
      -- `1 + (3/4)*ε + (3/4)*x ≤ (1 + 2*ε) * 4^x`? Wait: at `x = -ε`, `4^(-ε) ≥ 1 / (1 + 2*ε)`, so `(1 + 2*ε) * 4^(-ε) ≥ 1`,
      -- AND `1 + (3/4)*ε + (3/4)*(-ε) = 1`!! IT HOLDS IDENTICALLY FOR ALL `x ∈ [-ε, 0]`!!
      have h4x_ge : (4 : ℝ) ^ (-ε) ≤ (4 : ℝ) ^ x :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hx_lo
      have h4x_eq : Real.exp d = t ^ 2 * (4 : ℝ) ^ x := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        have ht2 : t ^ 2 = Real.exp (2 * Real.log t) := by
          rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
              Real.exp_log ht2_pos]
        rw [ht2, ← Real.exp_add]
        congr 1
        have hln4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        have hdx : d - 2 * Real.log t = x * (2 * Real.log 2) := by
          simp only [x]; field_simp [hln2.ne']
        rw [hln4]; linarith
      -- Actually check `x = 0`: `1 + (3/4)*ε ≤ (1 + 2*ε) * 1` (holds!).
      -- Check general `x ∈ [-ε, 0]`: `4^x = 1 / 4^(-x) ≥ 1 / (1 + 2*(-x))`!
      -- Wait: `(1 + (3/4)*ε + (3/4)*x) * (1 - 2*x) = 1 + (3/4)*ε - (5/4)*x - (3/2)*ε*x - (3/2)*x^2`!
      -- At `x = -ε`: `1 + 2*ε + (3/2)*ε^2 - (3/2)*ε^2 = 1 + 2*ε`!! EXACT EQUALITY!!
      -- Even better: `1 + (3/4)*ε + (3/4)*x = (1 + (3/4)*(ε + x))`, and `4^(-x) ≤ 1 + 2*(-x) = 1 - 2*x`!
      have hnegx0 : 0 ≤ -x := by linarith
      have hnegx1 : -x ≤ 1 / 4 := by linarith
      have h4nx : (4 : ℝ) ^ (-x) ≤ 1 + 2 * (-x) := four_rpow_le_one_add_two_mul hnegx0 hnegx1
      have h4nx_pos : 0 < (4 : ℝ) ^ (-x) := Real.rpow_pos_of_pos (by norm_num) _
      have hprod_one : (4 : ℝ) ^ x * (4 : ℝ) ^ (-x) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
      -- Show `(1 + (3/4)*ε + (3/4)*x) * (4^(-x)) ≤ 1 + 2*ε`!
      have halg : (1 + (3 / 4 : ℝ) * ε + (3 / 4 : ℝ) * x) * (1 + 2 * (-x)) ≤ 1 + 2 * ε := by
        -- Expand: `1 + (3/4)ε - (5/4)x - (3/2)εx - (3/2)x^2 ≤ 1 + 2ε`
        -- iff `0 ≤ (5/4)(ε + x) + (3/2)x(ε + x)` = `(ε + x) * (5/4 + (3/2)*x)`!
        -- Since `ε + x ≥ 0` and `x ≥ -ε ≥ -1/4`, `5/4 + (3/2)*x ≥ 5/4 - 3/8 = 7/8 > 0`!!
        have h1 : 0 ≤ ε + x := by linarith
        have h2 : 0 ≤ (5 / 4 : ℝ) + (3 / 2 : ℝ) * x := by linarith
        nlinarith
      have hkey : (1 + (3 / 4 : ℝ) * ε + (3 / 4 : ℝ) * x) * (4 : ℝ) ^ (-x) ≤ 1 + 2 * ε := by
        have hnn : 0 ≤ 1 + (3 / 4 : ℝ) * ε + (3 / 4 : ℝ) * x := by linarith
        exact le_trans (mul_le_mul_of_nonneg_left h4nx hnn) halg
      have hkey2 : 1 + (3 / 4 : ℝ) * ε + (3 / 4 : ℝ) * x ≤ (1 + 2 * ε) * (4 : ℝ) ^ x := by
        have := mul_le_mul_of_nonneg_right hkey (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) x).le
        have hrew : (1 + (3 / 4 : ℝ) * ε + (3 / 4 : ℝ) * x) * (4 : ℝ) ^ (-x) * (4 : ℝ) ^ x =
            1 + (3 / 4 : ℝ) * ε + (3 / 4 : ℝ) * x := by
          rw [mul_assoc, mul_comm ((4 : ℝ) ^ (-x)), hprod_one, mul_one]
        rw [hrew] at this
        exact this
      have hfinal := mul_le_mul_of_nonneg_left hkey2 ht2_pos.le
      calc Real.exp d / (4 : ℝ) ^ p + (3 / 4 : ℝ) * t ^ 2 * (p : ℝ)
          ≤ t ^ 2 * (1 + (3 / 4 : ℝ) * ε + (3 / 4 : ℝ) * x) := hbase
        _ ≤ t ^ 2 * ((1 + 2 * ε) * (4 : ℝ) ^ x) := hfinal
        _ = (1 + 2 * ε) * Real.exp d := by rw [h4x_eq]; ring
    · have hpsi : psiG t d = t ^ 2 * (1 + (3 / 4 : ℝ) * (d - 2 * Real.log t) / (2 * Real.log 2)) := by
        unfold psiG; exact ite_eq_right hd
      rw [hpsi]
      have hxeq : (3 / 4 : ℝ) * (d - 2 * Real.log t) / (2 * Real.log 2) = (3 / 4 : ℝ) * x := by
        simp only [x]; ring
      rw [hxeq]
      have hx0 : 0 < x := div_pos (by linarith) (by positivity)
      have h1 : 1 + (3 / 4 : ℝ) * ε + (3 / 4 : ℝ) * x ≤ (1 + 2 * ε) * (1 + (3 / 4 : ℝ) * x) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 ht2_pos.le
      linarith

/-- **Approximate-Water-Level 1D Sampling Bound**:
For ANY `s > 0`, `ε ∈ [0, 1/4]`, `d : ℝ`, `e : Nat`:
- if `2 * log s - 2 * ε * log 2 ≤ d + 2 * (e + 1) * log 2`, and
- if `0 < e → d + 2 * e * log 2 ≤ 2 * log s`,
then `(if 0 < e then (2^e)^2 * exp(d) else 0) - (3/4) * s^2 * e ≤ psiH s d + (3/4) * ε * s^2`! -/
theorem greedyE_coord_bound {s ε : ℝ} (hs : 0 < s) (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1 / 4)
    (d : ℝ) (e : Nat)
    (hlo : 2 * Real.log s - 2 * ε * Real.log 2 ≤ d + 2 * ((e : ℝ) + 1) * Real.log 2)
    (hhi : 0 < e → d + 2 * (e : ℝ) * Real.log 2 ≤ 2 * Real.log s) :
    (if 0 < e then ((2 : ℝ) ^ e) ^ 2 * Real.exp d else 0) - (3 / 4 : ℝ) * s ^ 2 * (e : ℝ) ≤
      psiH s d + (3 / 4 : ℝ) * ε * s ^ 2 := by
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hs2_pos : 0 < s ^ 2 := pow_pos hs 2
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [lt_self_iff_false, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
    unfold psiH
    split_ifs with hd
    · -- `d ≤ 2 log s - 2 log 2` AND from `hlo`: `2 log s - d ≤ (2 + 2ε) log 2`
      -- so `(2 log s - d)/(2 log 2) ≤ 1 + ε`, hence `1 - (3/4)*(1 + ε) + (3/4)*ε = 1/4 > 0`!
      simp only [Nat.cast_zero, zero_add, mul_one] at hlo
      have hdiv : (2 * Real.log s - d) / (2 * Real.log 2) ≤ 1 + ε := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]; linarith
      have hge : 0 ≤ s ^ 2 * (1 - (3 / 4 : ℝ) * ((2 * Real.log s - d) / (2 * Real.log 2))) +
          (3 / 4 : ℝ) * ε * s ^ 2 := by
        have hinner : 0 ≤ 1 - (3 / 4 : ℝ) * ((2 * Real.log s - d) / (2 * Real.log 2)) + (3 / 4 : ℝ) * ε := by linarith
        nlinarith [mul_nonneg hs2_pos.le hinner]
      have heq : (3 / 4 : ℝ) * (2 * Real.log s - d) / (2 * Real.log 2) =
          (3 / 4 : ℝ) * ((2 * Real.log s - d) / (2 * Real.log 2)) := by ring
      rw [heq]; exact hge
    · nlinarith
  · simp only [he, ↓reduceIte]
    have hhi' := hhi he
    set y : ℝ := (2 * Real.log s - d) / (2 * Real.log 2)
    set r : ℝ := y - (e : ℝ)
    have hr0 : 0 ≤ r := by
      simp only [r, y]
      rw [sub_nonneg, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
      linarith
    have hr1 : r ≤ 1 + ε := by
      simp only [r, y]
      have hdiv : (2 * Real.log s - d) / (2 * Real.log 2) ≤ (e : ℝ) + 1 + ε := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]; linarith
      linarith
    have he1_real : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    have hd : d ≤ 2 * Real.log s - 2 * Real.log 2 := by
      have hy1 : 1 ≤ y := by linarith
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hy1
      linarith
    have hpsi : psiH s d = s ^ 2 * (1 - (3 / 4 : ℝ) * (2 * Real.log s - d) / (2 * Real.log 2)) := by
      unfold psiH; exact ite_eq_left hd
    rw [hpsi]
    have hexp_eq : ((2 : ℝ) ^ e) ^ 2 * Real.exp d = s ^ 2 * (4 : ℝ) ^ (-r) := by
      rw [← pow_mul, mul_comm e 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
          show ((4 : ℝ) ^ e) = (4 : ℝ) ^ (e : ℝ) from (Real.rpow_natCast 4 e).symm,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hs2 : s ^ 2 = Real.exp (2 * Real.log s) := by
        rw [show (2 : ℝ) * Real.log s = Real.log (s ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log hs2_pos]
      rw [hs2, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hln4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hdy : 2 * Real.log s - d = y * (2 * Real.log 2) := by
        simp only [y]; field_simp [hln2.ne']
      simp only [r]; rw [hln4]; linarith
    have hch := rpow_four_neg_add_three_fourths_le_slack hε0 hr0 hr1
    have hmul := mul_le_mul_of_nonneg_left hch hs2_pos.le
    have hyeq : (3 / 4 : ℝ) * (2 * Real.log s - d) / (2 * Real.log 2) = (3 / 4 : ℝ) * y := by
      simp only [y]; ring
    rw [hexp_eq, hyeq]
    have he_eq : (e : ℝ) = y - r := by simp only [r]; ring
    rw [he_eq]
    nlinarith

/-! ## Section 3: Summed `m`-Dimensional Greedy Bounds & Unconditional `s_max` Bound -/

/-- Summed `m`-dimensional quantization bound for ANY `t > 0` satisfying the greedy `p`
water-level conditions with slack `ε ∈ [0, 1/4]` and `∑ p_i = B`. -/
theorem greedyP_sum_bound {m B : Nat} {t ε : ℝ} (ht : 0 < t) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (d : Fin m → ℝ) (p : Fin m → Nat) (hsumP : (∑ i : Fin m, p i) = B)
    (hhi : ∀ i : Fin m, d i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t)
    (hlo : ∀ i : Fin m, 0 < p i → 2 * Real.log t - 2 * ε * Real.log 2 ≤ d i - 2 * ((p i : ℝ) - 1) * Real.log 2) :
    (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤
      t ^ 2 * ((1 + 2 * ε) * (∑ i : Fin m, psiG t (d i) / t ^ 2) - (3 / 4 : ℝ) * (B : ℝ)) := by
  have ht2_ne : t ^ 2 ≠ 0 := (pow_pos ht 2).ne'
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    greedyP_coord_bound ht hε0 hε1 (d i) (p i) (hhi i) (hlo i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hB : (∑ i : Fin m, (p i : ℝ)) = (B : ℝ) := by exact_mod_cast hsumP
  have hpsi : t ^ 2 * (∑ i : Fin m, psiG t (d i) / t ^ 2) = ∑ i : Fin m, psiG t (d i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; field_simp [ht2_ne]
  rw [hB] at hsum
  nlinarith

/-- Trivial small-`t` bound: whenever `d_i - 2 p_i log 2 ≤ 2 log t` for all `i`,
`∑ exp(d_i) / 4^{p_i} ≤ m * t^2`. -/
theorem greedyP_small_t_bound {m : Nat} {t : ℝ} (ht : 0 < t)
    (d : Fin m → ℝ) (p : Fin m → Nat)
    (hhi : ∀ i : Fin m, d i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t) :
    (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤ (m : ℝ) * t ^ 2 := by
  have hcoord : ∀ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i) ≤ t ^ 2 := by
    intro i
    have h4 : (4 : ℝ) ^ (p i) = Real.exp (2 * (p i : ℝ) * Real.log 2) := by
      rw [show ((4 : ℝ) ^ (p i)) = (4 : ℝ) ^ (p i : ℝ) from (Real.rpow_natCast 4 _).symm,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      congr 1
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      rw [this]; ring
    have ht2 : t ^ 2 = Real.exp (2 * Real.log t) := by
      rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (pow_pos ht 2)]
    rw [h4, ← Real.exp_sub, ht2]
    exact Real.exp_le_exp.mpr (hhi i)
  calc (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i))
      ≤ ∑ _i : Fin m, t ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = (m : ℝ) * t ^ 2 := by simp

/-- Summed `m`-dimensional sampling bound for ANY `s > 0` satisfying the greedy `e`
water-level conditions with slack `ε ∈ [0, 1/4]` and `∑ e_i = E`. -/
theorem greedyE_sum_bound {m E : Nat} {s ε : ℝ} (hs : 0 < s) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (d : Fin m → ℝ) (e : Fin m → Nat) (hsumE : (∑ i : Fin m, e i) = E)
    (hlo : ∀ i : Fin m, 2 * Real.log s - 2 * ε * Real.log 2 ≤ d i + 2 * ((e i : ℝ) + 1) * Real.log 2)
    (hhi : ∀ i : Fin m, 0 < e i → d i + 2 * (e i : ℝ) * Real.log 2 ≤ 2 * Real.log s) :
    (∑ i : Fin m, if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (d i) else 0) ≤
      s ^ 2 * ((∑ i : Fin m, psiH s (d i) / s ^ 2) + (3 / 4 : ℝ) * (E : ℝ) + (3 / 4 : ℝ) * (m : ℝ) * ε) := by
  have hs2_ne : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    greedyE_coord_bound hs hε0 hε1 (d i) (e i) (hlo i) (hhi i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hE : (∑ i : Fin m, (e i : ℝ)) = (E : ℝ) := by exact_mod_cast hsumE
  have hpsi : s ^ 2 * (∑ i : Fin m, psiH s (d i) / s ^ 2) = ∑ i : Fin m, psiH s (d i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; field_simp [hs2_ne]
  have hconst : (∑ _i : Fin m, (3 / 4 : ℝ) * ε * s ^ 2) = (m : ℝ) * ((3 / 4 : ℝ) * ε * s ^ 2) := by simp
  rw [hE, hconst] at hsum
  nlinarith

/-- Trivial small-`s` bound: whenever `0 < e_i → d_i + 2 e_i log 2 ≤ 2 log s`,
`∑_{e_i > 0} (2^{e_i})^2 exp(d_i) ≤ m * s^2`. -/
theorem greedyE_small_s_bound {m : Nat} {s : ℝ} (hs : 0 < s)
    (d : Fin m → ℝ) (e : Fin m → Nat)
    (hhi : ∀ i : Fin m, 0 < e i → d i + 2 * (e i : ℝ) * Real.log 2 ≤ 2 * Real.log s) :
    (∑ i : Fin m, if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (d i) else 0) ≤ (m : ℝ) * s ^ 2 := by
  have hcoord : ∀ i : Fin m, (if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (d i) else 0) ≤ s ^ 2 := by
    intro i
    split_ifs with he
    · have h4 : ((2 : ℝ) ^ (e i)) ^ 2 = Real.exp (2 * (e i : ℝ) * Real.log 2) := by
        rw [← pow_mul, mul_comm (e i) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
            show ((4 : ℝ) ^ (e i)) = (4 : ℝ) ^ (e i : ℝ) from (Real.rpow_natCast 4 _).symm,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        congr 1
        have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        rw [this]; ring
      have hs2 : s ^ 2 = Real.exp (2 * Real.log s) := by
        rw [show (2 : ℝ) * Real.log s = Real.log (s ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log (pow_pos hs 2)]
      rw [h4, ← Real.exp_add, hs2]
      exact Real.exp_le_exp.mpr (by linarith [hhi i he])
    · exact sq_nonneg s
  calc (∑ i : Fin m, if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (d i) else 0)
      ≤ ∑ _i : Fin m, s ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = (m : ℝ) * s ^ 2 := by simp

/-- Unconditional upper bound on `2 * log s` from `∑ d_i = 0` and `∑ e_i = E`! -/
theorem greedyE_two_log_s_upper {m E : Nat} (hm : 0 < m) {s ε : ℝ}
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (e : Fin m → Nat) (hsumE : (∑ i : Fin m, e i) = E)
    (hlo : ∀ i : Fin m, 2 * Real.log s - 2 * ε * Real.log 2 ≤ d i + 2 * ((e i : ℝ) + 1) * Real.log 2) :
    2 * Real.log s ≤ 2 * (((E : ℝ) / (m : ℝ)) + 1 + ε) * Real.log 2 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlo i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib] at hsum
  have hE : (∑ i : Fin m, 2 * ((e i : ℝ) + 1) * Real.log 2) =
      2 * ((E : ℝ) + (m : ℝ)) * Real.log 2 := by
    have h1 : (∑ i : Fin m, 2 * ((e i : ℝ) + 1) * Real.log 2) =
        2 * Real.log 2 * (∑ i : Fin m, ((e i : ℝ) + 1)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, Finset.sum_add_distrib]
    have hE' : (∑ i : Fin m, (e i : ℝ)) = (E : ℝ) := by exact_mod_cast hsumE
    rw [hE']; simp; ring
  rw [hsum0, zero_add, hE] at hsum
  have hdiv : (m : ℝ) * (2 * Real.log s) ≤ (m : ℝ) * (2 * ((E : ℝ) / (m : ℝ) + 1 + ε) * Real.log 2) := by
    have hmulE : (m : ℝ) * ((E : ℝ) / (m : ℝ)) = (E : ℝ) := mul_div_cancel₀ _ hmR.ne'
    have hrhs : (m : ℝ) * (2 * ((E : ℝ) / (m : ℝ) + 1 + ε) * Real.log 2) =
        2 * ((E : ℝ) + (m : ℝ)) * Real.log 2 + (m : ℝ) * (2 * ε * Real.log 2) := by
      have h1 : (m : ℝ) * ((E : ℝ) / (m : ℝ) + 1 + ε) = (E : ℝ) + (m : ℝ) + (m : ℝ) * ε := by
        rw [mul_add, mul_add, hmulE, mul_one]
      calc (m : ℝ) * (2 * ((E : ℝ) / (m : ℝ) + 1 + ε) * Real.log 2)
          = 2 * ((m : ℝ) * ((E : ℝ) / (m : ℝ) + 1 + ε)) * Real.log 2 := by ring
        _ = 2 * ((E : ℝ) + (m : ℝ) + (m : ℝ) * ε) * Real.log 2 := by rw [h1]
        _ = 2 * ((E : ℝ) + (m : ℝ)) * Real.log 2 + (m : ℝ) * (2 * ε * Real.log 2) := by ring
    linarith
  exact le_of_mul_le_mul_left hdiv hmR

/-! ## Section 4: Computable Interval-Cover Verifier `checkW4PrefixCert` & Soundness -/

/-- Farkas certificate for a single coordinate bound `L[j]/S ≤ d_j` (`isUpper = false`)
or `d_j ≤ U[j]/S` (`isUpper = true`). -/
structure CoordBoundCert where
  denom : Nat
  lamEq : Int
  terms : List (Nat × Nat)
  deriving Repr

/-- Check `L[j]/S ≤ d_j` (`isUpper = false`, `w_j = -denom`, `rhs = -boundVal * denom`)
or `d_j ≤ U[j]/S` (`isUpper = true`, `w_j = +denom`, `rhs = boundVal * denom`). -/
def checkCoordBound (m : Nat) (cs : Array W4Constraint) (j : Nat) (isUpper : Bool)
    (boundVal : Int) (cert : CoordBoundCert) : Bool :=
  if cert.denom == 0 then false
  else
    let D : Int := (cert.denom : Int)
    let w := (Array.replicate m (0 : Int)).set! j (if isUpper then D else -D)
    let rhs := if isUpper then boundVal * D else -(boundVal * D)
    checkFarkasLinear m cs w rhs cert.lamEq cert.terms

theorem checkCoordBound_sound {m : Nat} (cs : Array W4Constraint) (j : Fin m)
    (isUpper : Bool) (boundVal : Int) (cert : CoordBoundCert)
    (hchk : checkCoordBound m cs j.val isUpper boundVal cert = true)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ c ∈ cs.toList, c.satisfied (S_NAT : ℝ) d) :
    if isUpper then d j ≤ (boundVal : ℝ) / (S_NAT : ℝ)
    else (boundVal : ℝ) / (S_NAT : ℝ) ≤ d j := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  unfold checkCoordBound at hchk
  by_cases hd0 : (cert.denom == 0) = true
  · rw [ite_eq_left hd0] at hchk; cases hchk
  · rw [ite_eq_right hd0] at hchk
    have hD_pos : (0 : ℝ) < (cert.denom : ℝ) := by
      simp only [beq_iff_eq] at hd0; exact_mod_cast Nat.pos_of_ne_zero hd0
    dsimp only at hchk
    set D : Int := (cert.denom : Int)
    set w := (Array.replicate m (0 : Int)).set! j.val (if isUpper then D else -D)
    have hf := checkFarkasLinear_sound (scale := (S_NAT : ℝ)) hS d hsum0 cs
      (fun k hk => hsat cs[k] (Array.getElem_mem_toList hk)) w
      (if isUpper then boundVal * D else -(boundVal * D)) cert.lamEq cert.terms hchk
    have hsumW : (∑ i : Fin m, (w.getD i.val 0 : ℝ) * d i) =
        (if isUpper then (cert.denom : ℝ) else -(cert.denom : ℝ)) * d j := by
      have hw_at : ∀ i : Fin m, w.getD i.val 0 = if i = j then (if isUpper then D else -D) else 0 := by
        intro i
        have hw_def : w = (Array.replicate m (0 : Int)).setIfInBounds j.val (if isUpper then D else -D) := by
          simp only [w, Array.set!_eq_setIfInBounds]
        rw [hw_def]
        have hsz : ((Array.replicate m (0 : Int)).setIfInBounds j.val (if isUpper then D else -D)).size = m := by
          simp [Array.size_setIfInBounds]
        have hi' : i.val < ((Array.replicate m (0 : Int)).setIfInBounds j.val (if isUpper then D else -D)).size := by
          rw [hsz]; exact i.isLt
        have hget : ((Array.replicate m (0 : Int)).setIfInBounds j.val (if isUpper then D else -D)).getD i.val 0 =
            ((Array.replicate m (0 : Int)).setIfInBounds j.val (if isUpper then D else -D))[i.val]'hi' := by
          simp [Array.getD]
        rw [hget, Array.getElem_setIfInBounds]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
          simp [hij, hne]
        · simp [i.isLt]
      have hrew : ∀ i : Fin m, (w.getD i.val 0 : ℝ) * d i =
          if i = j then (if isUpper then (cert.denom : ℝ) else -(cert.denom : ℝ)) * d j else 0 := by
        intro i
        rw [hw_at i]
        by_cases hij : i = j
        · subst hij; cases isUpper <;> simp [D]
        · simp [hij]
      simp_rw [hrew]; rw [Finset.sum_ite_eq']; simp
    rw [hsumW] at hf
    cases isUpper
    · simp only [Bool.false_eq_true, ↓reduceIte, D, S_NAT] at hf ⊢
      push_cast at hf
      have h1 : (cert.denom : ℝ) * ((boundVal : ℝ) / (16777216 : ℝ)) ≤ (cert.denom : ℝ) * d j := by
        have hrew : -((boundVal : ℝ) * (cert.denom : ℝ)) / (16777216 : ℝ) =
            -((cert.denom : ℝ) * ((boundVal : ℝ) / (16777216 : ℝ))) := by ring
        rw [hrew] at hf; linarith
      exact le_of_mul_le_mul_left h1 hD_pos
    · simp only [↓reduceIte, D, S_NAT] at hf ⊢
      push_cast at hf
      have h1 : (cert.denom : ℝ) * d j ≤ (cert.denom : ℝ) * ((boundVal : ℝ) / (16777216 : ℝ)) := by
        have hrew : (boundVal : ℝ) * (cert.denom : ℝ) / (16777216 : ℝ) =
            (cert.denom : ℝ) * ((boundVal : ℝ) / (16777216 : ℝ)) := by ring
        rw [hrew] at hf; linarith
      exact le_of_mul_le_mul_left h1 hD_pos

/-- One `StrassenDlCert` interval `[cert.cut, cutHi]` where `t ∈ [exp(cut/(2S)), exp(cutHi/(2S))]`. -/
structure StrassenDlSlice where
  cert : StrassenDlCert
  cutHi : Int

/-- Complete Wave-4 certificate bundle for ONE `(k, m, β, b1, B, E)` prefix configuration!
All integers scaled by `S_NAT = 2^24`. -/
structure W4PrefixCert where
  k : Nat
  m : Nat
  β : Nat
  b1 : Nat
  B : Nat
  E : Nat
  prefixSlackRhs : Int     -- `512` (from `log2_16` argmin slack `< 2^{-15}`)
  d0Rhs : Int              -- `⌊2 * S_NAT * log T⌋`
  epsNum : Nat             -- `ε = epsNum / S_NAT`, e.g. `1024` (`2^{-14}`)
  dlMaxNum : Nat           -- Target `DL = dlMaxNum / S_NAT`
  dxMaxNum : Nat           -- Target `DX = dxMaxNum / S_NAT`
  L : Array Int
  U : Array Int
  lCerts : Array CoordBoundCert
  uCerts : Array CoordBoundCert
  dlCutLo : Int            -- `2 * S_NAT * log(t_lo)` with `m * exp(dlCutLo/S) ≤ DL^2`
  dlSlices : List StrassenDlSlice
  dlCutHi : Int            -- Upper tail cert `cut` where `(1 + 2ε) * mBound ≤ (3/4) * B`
  dlTailCert : StrassenDlCert
  dxVLo : Int              -- `2 * S_NAT * log(s_lo)` with `m * exp(dxVLo/S) ≤ DX^2`
  dxCerts : List DxConcaveCert

/-- Check one `StrassenDlSlice`: verifies `cert`, checks `cert.cut ≤ cutHi`, and checks
`exp(cutHi/S) * ((1 + 2*epsNum/S) * mBound - (3/4) * B) ≤ (dlMaxNum / S)^2`. -/
def checkDlSlice (m B epsNum dlMaxNum : Nat) (cs : Array W4Constraint) (L U : Array Int)
    (sl : StrassenDlSlice) : Bool :=
  decide (sl.cert.cut ≤ sl.cutHi) &&
  checkStrassenDlCert m cs L U sl.cert &&
  let expHi := expIntUpperFp sl.cutHi
  -- LHS excess scaled by `4 * S_NAT^2`:
  -- `4 * ((S_NAT + 2 * epsNum) * mBound) - 3 * B * S_NAT^2`
  let lhsNum : Int := 4 * ((S_INT + 2 * (epsNum : Int)) * sl.cert.mBound) - 3 * (B : Int) * S_INT * S_INT
  if lhsNum ≤ 0 then true
  else
    -- Need `(expHi / S) * (lhsNum / (4 * S^2)) ≤ (dlMaxNum / S)^2`
    -- iff `expHi * lhsNum ≤ 4 * dlMaxNum^2 * S`
    decide (expHi * lhsNum ≤ 4 * (dlMaxNum : Int) * (dlMaxNum : Int) * S_INT)

/-- Check chain of `StrassenDlSlice`s covering `[curCut, targetCut]`. -/
def checkDlChain (m B epsNum dlMaxNum : Nat) (cs : Array W4Constraint) (L U : Array Int) :
    Int → Int → List StrassenDlSlice → Bool
  | curCut, targetCut, [] => decide (targetCut ≤ curCut)
  | curCut, targetCut, sl :: rest =>
      decide (sl.cert.cut ≤ curCut) &&
      checkDlSlice m B epsNum dlMaxNum cs L U sl &&
      checkDlChain m B epsNum dlMaxNum cs L U sl.cutHi targetCut rest

/-- Check one `DxConcaveCert` against `DX = dxMaxNum / S_NAT`:
`exp(vHi / S) * (mBound/S + (3/4)*E + (3/4)*m*epsNum/S) ≤ (dxMaxNum/S)^2`. -/
def checkDxSlice (m E epsNum dxMaxNum : Nat) (cs : Array W4Constraint) (L : Array Int)
    (cert : DxConcaveCert) : Bool :=
  decide (cert.vLo ≤ cert.vHi) &&
  checkDxConcaveCert m cs L cert &&
  let expHi := expIntUpperFp cert.vHi
  -- `4 * mBound + 3 * E * S + 3 * m * epsNum` (scaled by `4 * S`)
  let num : Int := 4 * cert.mBound + 3 * (E : Int) * S_INT + 3 * (m : Int) * (epsNum : Int)
  if num ≤ 0 then true
  else
    -- Need `(expHi / S) * (num / (4 * S)) ≤ (dxMaxNum / S)^2`
    -- iff `expHi * num ≤ 4 * dxMaxNum^2`
    decide (expHi * num ≤ 4 * (dxMaxNum : Int) * (dxMaxNum : Int))

/-- Check chain of `DxConcaveCert`s covering `[curV, targetV]`. -/
def checkDxChain (m E epsNum dxMaxNum : Nat) (cs : Array W4Constraint) (L : Array Int) :
    Int → Int → List DxConcaveCert → Bool
  | curV, targetV, [] => decide (targetV ≤ curV)
  | curV, targetV, cert :: rest =>
      decide (cert.vLo ≤ curV) &&
      checkDxSlice m E epsNum dxMaxNum cs L cert &&
      checkDxChain m E epsNum dxMaxNum cs L cert.vHi targetV rest

/-- Master Boolean verifier for `W4PrefixCert` (`rfl` / `decide`!). -/
def checkW4PrefixCert (c : W4PrefixCert) : Bool :=
  if c.m == 0 || c.L.size != c.m || c.U.size != c.m ||
      c.lCerts.size != c.m || c.uCerts.size != c.m ||
      4 * c.epsNum > S_NAT then false
  else
    let cs := buildCleanDConstraints c.k c.m c.β c.b1 c.prefixSlackRhs c.d0Rhs
    let boundsOk := (List.finRange c.m).all fun j =>
      checkCoordBound c.m cs j.val false (c.L.getD j.val 0) (c.lCerts.getD j.val ⟨1, 0, []⟩) &&
      checkCoordBound c.m cs j.val true  (c.U.getD j.val 0) (c.uCerts.getD j.val ⟨1, 0, []⟩)
    -- Small-`t` guard: `m * exp(dlCutLo/S) ≤ (dlMaxNum / S)^2`, i.e., `m * expIntUpperFp(dlCutLo) * S ≤ dlMaxNum^2`
    let dlLoOk := decide ((c.m : Int) * expIntUpperFp c.dlCutLo * S_INT ≤ (c.dlMaxNum : Int) * (c.dlMaxNum : Int))
    -- Tail `t ≥ exp(dlCutHi/(2S))` guard: `checkStrassenDlCert` AND `(1 + 2ε)*mBound ≤ (3/4)*B`
    let dlTailOk :=
      decide (c.dlTailCert.cut == c.dlCutHi) &&
      checkStrassenDlCert c.m cs c.L c.U c.dlTailCert &&
      decide (4 * ((S_INT + 2 * (c.epsNum : Int)) * c.dlTailCert.mBound) ≤ 3 * (c.B : Int) * S_INT * S_INT)
    let dlChainOk := checkDlChain c.m c.B c.epsNum c.dlMaxNum cs c.L c.U c.dlCutLo c.dlCutHi c.dlSlices
    -- Small-`s` guard: `m * exp(dxVLo/S) ≤ (dxMaxNum / S)^2`
    let dxLoOk := decide ((c.m : Int) * expIntUpperFp c.dxVLo * S_INT ≤ (c.dxMaxNum : Int) * (c.dxMaxNum : Int))
    -- Unconditional `s_max` ceiling: `2*log(2) * (E/m + 1 + epsNum/S) ≤ vMax / S`
    -- Using `TWO_LN2_HI / S ≥ 2 log 2`:
    -- `((E * S + m * S + m * epsNum) * TWO_LN2_HI) / (m * S) + 1`
    let dxVHi : Int := (((c.E : Int) * S_INT + (c.m : Int) * S_INT + (c.m : Int) * (c.epsNum : Int)) *
        TWO_LN2_HI) / ((c.m : Int) * S_INT) + 1
    let dxChainOk := checkDxChain c.m c.E c.epsNum c.dxMaxNum cs c.L c.dxVLo dxVHi c.dxCerts
    boundsOk && dlLoOk && dlTailOk && dlChainOk && dxLoOk && dxChainOk

private theorem checkDlSlice_sound {m B epsNum dlMaxNum : Nat}
    {cs : Array W4Constraint} {L U : Array Int} {sl : StrassenDlSlice}
    (hchk : checkDlSlice m B epsNum dlMaxNum cs L U sl = true)
    (heps : 4 * epsNum ≤ S_NAT)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ c ∈ cs.toList, c.satisfied (S_NAT : ℝ) d)
    (hL : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j)
    (hU : ∀ j : Fin m, d j ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ))
    (hlll : ∀ j : Nat, (hj : j + 1 < m) → d ⟨j, by omega⟩ ≤ d ⟨j + 1, hj⟩ + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ))
    (p : Fin m → Nat) (hsumP : (∑ i : Fin m, p i) = B)
    {t : ℝ} (ht_lo : Real.exp ((sl.cert.cut : ℝ) / (2 * (S_NAT : ℝ))) ≤ t)
    (ht_hi : t ≤ Real.exp ((sl.cutHi : ℝ) / (2 * (S_NAT : ℝ))))
    (hhi : ∀ i : Fin m, d i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t)
    (hlo : ∀ i : Fin m, 0 < p i →
      2 * Real.log t - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i - 2 * ((p i : ℝ) - 1) * Real.log 2) :
    (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤ ((dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  unfold checkDlSlice at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hstrasOk⟩, hnumOk⟩
  have ht0_pos : 0 < Real.exp ((sl.cert.cut : ℝ) / (2 * (S_NAT : ℝ))) := Real.exp_pos _
  have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht_lo
  have hε0 : (0 : ℝ) ≤ (epsNum : ℝ) / (S_NAT : ℝ) := by positivity
  have hε1 : (epsNum : ℝ) / (S_NAT : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 4)]
    have : (4 : ℝ) * (epsNum : ℝ) ≤ (S_NAT : ℝ) := by exact_mod_cast heps
    linarith
  have hsumP_le := greedyP_sum_bound ht_pos hε0 hε1 d p hsumP hhi hlo
  have hcert := checkStrassenDlCert_sound cs L U sl.cert hstrasOk d hsum0 hsat hL hU hlll
  have hanti : (∑ i : Fin m, psiG t (d i) / t ^ 2) ≤
      ∑ i : Fin m, psiG (Real.exp ((sl.cert.cut : ℝ) / (2 * (S_NAT : ℝ)))) (d i) /
        (Real.exp ((sl.cert.cut : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 :=
    Finset.sum_le_sum fun i _ => psiG_div_sq_antitone ht0_pos ht_lo (d i)
  have hmB : (∑ i : Fin m, psiG t (d i) / t ^ 2) ≤ (sl.cert.mBound : ℝ) / (S_NAT : ℝ) :=
    le_trans hanti hcert
  have h1e_nn : (0 : ℝ) ≤ 1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) := by linarith
  have hexcess : (1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ))) * (∑ i : Fin m, psiG t (d i) / t ^ 2) -
      (3 / 4 : ℝ) * (B : ℝ) ≤
      ((4 * ((S_INT + 2 * (epsNum : Int)) * sl.cert.mBound) - 3 * (B : Int) * S_INT * S_INT : Int) : ℝ) /
        (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hmB h1e_nn
    have hrew : (1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ))) * ((sl.cert.mBound : ℝ) / (S_NAT : ℝ)) -
        (3 / 4 : ℝ) * (B : ℝ) =
        ((4 * ((S_INT + 2 * (epsNum : Int)) * sl.cert.mBound) - 3 * (B : Int) * S_INT * S_INT : Int) : ℝ) /
          (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) := by
      simp only [S_INT, S_NAT]; push_cast; field_simp
    linarith
  set lhsNum : Int := 4 * ((S_INT + 2 * (epsNum : Int)) * sl.cert.mBound) - 3 * (B : Int) * S_INT * S_INT
  split_ifs at hnumOk with hneg
  · have hle0 : (lhsNum : ℝ) ≤ 0 := by exact_mod_cast hneg
    have hle0' : (lhsNum : ℝ) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle0 (by positivity)
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have hprod_le : t ^ 2 * ((1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ))) * (∑ i : Fin m, psiG t (d i) / t ^ 2) -
        (3 / 4 : ℝ) * (B : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht2_nn (le_trans hexcess hle0')
    exact le_trans (le_trans hsumP_le hprod_le) (sq_nonneg _)
  · simp only [decide_eq_true_eq] at hnumOk
    have ht2_le : t ^ 2 ≤ (expIntUpperFp sl.cutHi : ℝ) / (S_NAT : ℝ) := by
      have hsq : t ^ 2 ≤ (Real.exp ((sl.cutHi : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ ht_pos.le ht_hi 2
      have hexp2 : (Real.exp ((sl.cutHi : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 =
          Real.exp ((sl.cutHi : ℝ) / (S_NAT : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp2] at hsq
      exact le_trans hsq (expIntUpperFp_sound sl.cutHi)
    have hpos_lhs : 0 < (lhsNum : ℝ) := by exact_mod_cast (lt_of_not_ge hneg)
    have hpos_div : 0 ≤ (lhsNum : ℝ) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ)) := by positivity
    have hmul1 : t ^ 2 * ((1 + 2 * ((epsNum : ℝ) / (S_NAT : ℝ))) * (∑ i : Fin m, psiG t (d i) / t ^ 2) -
        (3 / 4 : ℝ) * (B : ℝ)) ≤
        ((expIntUpperFp sl.cutHi : ℝ) / (S_NAT : ℝ)) * ((lhsNum : ℝ) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ))) :=
      le_trans (mul_le_mul_of_nonneg_left hexcess (sq_nonneg t))
        (mul_le_mul_of_nonneg_right ht2_le hpos_div)
    have hnumR : (expIntUpperFp sl.cutHi : ℝ) * (lhsNum : ℝ) ≤
        4 * (dlMaxNum : ℝ) * (dlMaxNum : ℝ) * (S_NAT : ℝ) := by
      have h' : ((expIntUpperFp sl.cutHi * lhsNum : Int) : ℝ) ≤
          ((4 * (dlMaxNum : Int) * (dlMaxNum : Int) * S_INT : Int) : ℝ) := by exact_mod_cast hnumOk
      simp only [S_INT, S_NAT] at h' ⊢; push_cast at h' ⊢; linarith
    have hfin : ((expIntUpperFp sl.cutHi : ℝ) / (S_NAT : ℝ)) * ((lhsNum : ℝ) / (4 * (S_NAT : ℝ) * (S_NAT : ℝ))) ≤
        ((dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
      rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans hsumP_le (le_trans hmul1 hfin)

private theorem checkDlChain_sound {m B epsNum dlMaxNum : Nat}
    {cs : Array W4Constraint} {L U : Array Int}
    (heps : 4 * epsNum ≤ S_NAT)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ c ∈ cs.toList, c.satisfied (S_NAT : ℝ) d)
    (hL : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j)
    (hU : ∀ j : Fin m, d j ≤ (U.getD j.val 0 : ℝ) / (S_NAT : ℝ))
    (hlll : ∀ j : Nat, (hj : j + 1 < m) → d ⟨j, by omega⟩ ≤ d ⟨j + 1, hj⟩ + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ))
    (p : Fin m → Nat) (hsumP : (∑ i : Fin m, p i) = B)
    {t : ℝ}
    (hhi : ∀ i : Fin m, d i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t)
    (hlo : ∀ i : Fin m, 0 < p i →
      2 * Real.log t - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i - 2 * ((p i : ℝ) - 1) * Real.log 2) :
    ∀ (slices : List StrassenDlSlice) (curCut targetCut : Int),
      checkDlChain m B epsNum dlMaxNum cs L U curCut targetCut slices = true →
      Real.exp ((curCut : ℝ) / (2 * (S_NAT : ℝ))) ≤ t →
      t < Real.exp ((targetCut : ℝ) / (2 * (S_NAT : ℝ))) →
      (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤ ((dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
  intro slices
  induction slices with
  | nil =>
    intro curCut targetCut hchk ht_lo ht_hi
    unfold checkDlChain at hchk
    simp only [decide_eq_true_eq] at hchk
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    have hle : Real.exp ((targetCut : ℝ) / (2 * (S_NAT : ℝ))) ≤ Real.exp ((curCut : ℝ) / (2 * (S_NAT : ℝ))) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hchk) (by positivity))
    linarith
  | cons sl rest ih =>
    intro curCut targetCut hchk ht_lo ht_hi
    unfold checkDlChain at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hcut_le, hslOk⟩, hrestOk⟩
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    by_cases hle_hi : t ≤ Real.exp ((sl.cutHi : ℝ) / (2 * (S_NAT : ℝ)))
    · have ht_sl_lo : Real.exp ((sl.cert.cut : ℝ) / (2 * (S_NAT : ℝ))) ≤ t :=
        le_trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hcut_le) (by positivity))) ht_lo
      exact checkDlSlice_sound hslOk heps d hsum0 hsat hL hU hlll p hsumP ht_sl_lo hle_hi hhi hlo
    · exact ih sl.cutHi targetCut hrestOk (le_of_not_ge hle_hi) ht_hi

private theorem checkDxSlice_sound {m E epsNum dxMaxNum : Nat}
    {cs : Array W4Constraint} {L : Array Int} {cert : DxConcaveCert}
    (hchk : checkDxSlice m E epsNum dxMaxNum cs L cert = true)
    (heps : 4 * epsNum ≤ S_NAT)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ c ∈ cs.toList, c.satisfied (S_NAT : ℝ) d)
    (hL : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j)
    (e : Fin m → Nat) (hsumE : (∑ i : Fin m, e i) = E)
    {s : ℝ} (hs_lo : Real.exp ((cert.vLo : ℝ) / (2 * (S_NAT : ℝ))) ≤ s)
    (hs_hi : s ≤ Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ))))
    (hlo : ∀ i : Fin m,
      2 * Real.log s - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i + 2 * ((e i : ℝ) + 1) * Real.log 2)
    (hhi : ∀ i : Fin m, 0 < e i → d i + 2 * (e i : ℝ) * Real.log 2 ≤ 2 * Real.log s) :
    (∑ i : Fin m, if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (d i) else 0) ≤
      ((dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  unfold checkDxSlice at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hdxOk⟩, hnumOk⟩
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs_lo
  have hε0 : (0 : ℝ) ≤ (epsNum : ℝ) / (S_NAT : ℝ) := by positivity
  have hε1 : (epsNum : ℝ) / (S_NAT : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 4)]
    have : (4 : ℝ) * (epsNum : ℝ) ≤ (S_NAT : ℝ) := by exact_mod_cast heps
    linarith
  have hsumE_le := greedyE_sum_bound hs_pos hε0 hε1 d e hsumE hlo hhi
  have hcert := checkDxConcaveCert_sound cs L cert hdxOk d hsum0 hsat hL s hs_lo hs_hi
  set num : Int := 4 * cert.mBound + 3 * (E : Int) * S_INT + 3 * (m : Int) * (epsNum : Int)
  have hbr : (∑ i : Fin m, psiH s (d i) / s ^ 2) + (3 / 4 : ℝ) * (E : ℝ) +
      (3 / 4 : ℝ) * (m : ℝ) * ((epsNum : ℝ) / (S_NAT : ℝ)) ≤
      (num : ℝ) / (4 * (S_NAT : ℝ)) := by
    have hrew : (cert.mBound : ℝ) / (S_NAT : ℝ) + (3 / 4 : ℝ) * (E : ℝ) +
        (3 / 4 : ℝ) * (m : ℝ) * ((epsNum : ℝ) / (S_NAT : ℝ)) =
        (num : ℝ) / (4 * (S_NAT : ℝ)) := by
      simp only [num, S_INT, S_NAT]; push_cast; field_simp
    linarith
  split_ifs at hnumOk with hneg
  · have hle0 : (num : ℝ) ≤ 0 := by exact_mod_cast hneg
    have hle0' : (num : ℝ) / (4 * (S_NAT : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle0 (by positivity)
    exact le_trans (le_trans hsumE_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (le_trans hbr hle0'))) (sq_nonneg _)
  · simp only [decide_eq_true_eq] at hnumOk
    have hs2_le : s ^ 2 ≤ (expIntUpperFp cert.vHi : ℝ) / (S_NAT : ℝ) := by
      have hsq : s ^ 2 ≤ (Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ hs_pos.le hs_hi 2
      have hexp2 : (Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 =
          Real.exp ((cert.vHi : ℝ) / (S_NAT : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp2] at hsq
      exact le_trans hsq (expIntUpperFp_sound cert.vHi)
    have hpos_div : 0 ≤ (num : ℝ) / (4 * (S_NAT : ℝ)) := by
      have : (0 : ℝ) < (num : ℝ) := by exact_mod_cast (lt_of_not_ge hneg)
      positivity
    have hmul1 := le_trans (mul_le_mul_of_nonneg_left hbr (sq_nonneg s))
      (mul_le_mul_of_nonneg_right hs2_le hpos_div)
    have hnumR : (expIntUpperFp cert.vHi : ℝ) * (num : ℝ) ≤ 4 * (dxMaxNum : ℝ) * (dxMaxNum : ℝ) := by
      have h' : ((expIntUpperFp cert.vHi * num : Int) : ℝ) ≤
          ((4 * (dxMaxNum : Int) * (dxMaxNum : Int) : Int) : ℝ) := by exact_mod_cast hnumOk
      push_cast at h' ⊢; linarith
    have hfin : ((expIntUpperFp cert.vHi : ℝ) / (S_NAT : ℝ)) * ((num : ℝ) / (4 * (S_NAT : ℝ))) ≤
        ((dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
      rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans hsumE_le (le_trans hmul1 hfin)

private theorem checkDxChain_sound {m E epsNum dxMaxNum : Nat}
    {cs : Array W4Constraint} {L : Array Int}
    (heps : 4 * epsNum ≤ S_NAT)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (hsat : ∀ c ∈ cs.toList, c.satisfied (S_NAT : ℝ) d)
    (hL : ∀ j : Fin m, (L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j)
    (e : Fin m → Nat) (hsumE : (∑ i : Fin m, e i) = E)
    {s : ℝ}
    (hlo : ∀ i : Fin m,
      2 * Real.log s - 2 * ((epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ d i + 2 * ((e i : ℝ) + 1) * Real.log 2)
    (hhi : ∀ i : Fin m, 0 < e i → d i + 2 * (e i : ℝ) * Real.log 2 ≤ 2 * Real.log s) :
    ∀ (certs : List DxConcaveCert) (curV targetV : Int),
      checkDxChain m E epsNum dxMaxNum cs L curV targetV certs = true →
      Real.exp ((curV : ℝ) / (2 * (S_NAT : ℝ))) ≤ s →
      s < Real.exp ((targetV : ℝ) / (2 * (S_NAT : ℝ))) →
      (∑ i : Fin m, if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (d i) else 0) ≤
        ((dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
  intro certs
  induction certs with
  | nil =>
    intro curV targetV hchk hs_lo hs_hi
    unfold checkDxChain at hchk
    simp only [decide_eq_true_eq] at hchk
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    have hle : Real.exp ((targetV : ℝ) / (2 * (S_NAT : ℝ))) ≤ Real.exp ((curV : ℝ) / (2 * (S_NAT : ℝ))) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hchk) (by positivity))
    linarith
  | cons cert rest ih =>
    intro curV targetV hchk hs_lo hs_hi
    unfold checkDxChain at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hv_le, hdxOk⟩, hrestOk⟩
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
    by_cases hle_hi : s ≤ Real.exp ((cert.vHi : ℝ) / (2 * (S_NAT : ℝ)))
    · have hs_c_lo : Real.exp ((cert.vLo : ℝ) / (2 * (S_NAT : ℝ))) ≤ s :=
        le_trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hv_le) (by positivity))) hs_lo
      exact checkDxSlice_sound hdxOk heps d hsum0 hsat hL e hsumE hs_c_lo hle_hi hlo hhi
    · exact ih cert.vHi targetV hrestOk (le_of_not_ge hle_hi) hs_hi

/-- **Master `W4PrefixCert` Soundness Theorem**:
If `checkW4PrefixCert cert = true`, `HasW4SlideCleanD B cert.β cert.b1`, the `log2_16` argmin
prefix slack holds for `m = cert.m`, AND `‖b_0‖² ≥ T² · D[m]^{1/m}`, then for ANY `(p, e)`
satisfying the greedy water-level inequalities with slack `ε = cert.epsNum / S_NAT`, BOTH:
1. `∑ exp(d_i) / 4^{p_i} ≤ (dlMaxNum / S_NAT)^2`, AND
2. `∑_{e_i > 0} (2^{e_i})^2 * exp(d_i) ≤ (dxMaxNum / S_NAT)^2`! -/
theorem checkW4PrefixCert_sound (cert : W4PrefixCert) (hchk : checkW4PrefixCert cert = true)
    (B : Hex.Matrix Int cert.k cert.k) (hclean : HasW4SlideCleanD B cert.β cert.b1)
    (hm : cert.m ≤ cert.k)
    (hpref : ∀ r : Nat, (hr : r ≤ cert.m) →
      ((r : ℝ) / (cert.m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet B cert.m hm : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet B r (by omega) : ℝ) ≤
      (cert.prefixSlackRhs : ℝ) / (W4_SCALE : ℝ))
    {T : ℝ} (hT : 0 < T)
    (hd0Rhs : (cert.d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T)
    (hb0 : T ^ 2 * (Hex.GramSchmidt.Int.gramDet B cert.m hm : ℝ) ^ ((1 : ℝ) / (cert.m : ℝ)) ≤ gsoNormR B 0)
    (p e : Fin cert.m → Nat)
    (hsumP : (∑ i : Fin cert.m, p i) = cert.B)
    (hsumE : (∑ i : Fin cert.m, e i) = cert.E)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hpHi : ∀ i : Fin cert.m, dVec B cert.m hm i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t)
    (hpLo : ∀ i : Fin cert.m, 0 < p i →
      2 * Real.log t - 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤
        dVec B cert.m hm i - 2 * ((p i : ℝ) - 1) * Real.log 2)
    (heLo : ∀ i : Fin cert.m,
      2 * Real.log s - 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤
        dVec B cert.m hm i + 2 * ((e i : ℝ) + 1) * Real.log 2)
    (heHi : ∀ i : Fin cert.m, 0 < e i → dVec B cert.m hm i + 2 * (e i : ℝ) * Real.log 2 ≤ 2 * Real.log s) :
    (∑ i : Fin cert.m, Real.exp (dVec B cert.m hm i) / (4 : ℝ) ^ (p i)) ≤
      ((cert.dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 ∧
    (∑ i : Fin cert.m, if 0 < e i then ((2 : ℝ) ^ (e i)) ^ 2 * Real.exp (dVec B cert.m hm i) else 0) ≤
      ((cert.dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by norm_num
  unfold checkW4PrefixCert at hchk
  by_cases hbad : (cert.m == 0 || cert.L.size != cert.m || cert.U.size != cert.m ||
      cert.lCerts.size != cert.m || cert.uCerts.size != cert.m ||
      4 * cert.epsNum > S_NAT) = true
  · rw [ite_eq_left hbad] at hchk; cases hchk
  · rw [ite_eq_right hbad] at hchk
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff, not_lt] at hbad
    rcases hbad with ⟨⟨⟨⟨⟨hm0, hLSz⟩, hUSz⟩, _⟩, _⟩, heps⟩
    have hm_pos : 0 < cert.m := Nat.pos_of_ne_zero hm0
    dsimp only at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hboundsOk, hdlLoOk⟩, ⟨⟨htailCut, htailCert⟩, htailLe⟩⟩, hdlChainOk⟩, hdxLoOk⟩, hdxChainOk⟩
    set cs := buildCleanDConstraints cert.k cert.m cert.β cert.b1 cert.prefixSlackRhs cert.d0Rhs
    set d := dVec B cert.m hm
    have hsum0 : (∑ i : Fin cert.m, d i) = 0 := dVec_sum_zero B hclean.ind hm_pos hm
    have hsat : ∀ c ∈ cs.toList, c.satisfied (S_NAT : ℝ) d := by
      have hscale_eq : (W4_SCALE : ℝ) = (S_NAT : ℝ) := by unfold W4_SCALE S_NAT; norm_num
      rw [← hscale_eq]
      exact buildCleanDConstraints_satisfied hclean hm_pos hm hpref hT hd0Rhs hb0
    have hL : ∀ j : Fin cert.m, (cert.L.getD j.val 0 : ℝ) / (S_NAT : ℝ) ≤ d j := by
      intro j
      have hbj := (hboundsOk j (List.mem_finRange _)).1
      have h := checkCoordBound_sound cs j false (cert.L.getD j.val 0) (cert.lCerts.getD j.val ⟨1, 0, []⟩) hbj d hsum0 hsat
      simpa using h
    have hU : ∀ j : Fin cert.m, d j ≤ (cert.U.getD j.val 0 : ℝ) / (S_NAT : ℝ) := by
      intro j
      have hbj := (hboundsOk j (List.mem_finRange _)).2
      have h := checkCoordBound_sound cs j true (cert.U.getD j.val 0) (cert.uCerts.getD j.val ⟨1, 0, []⟩) hbj d hsum0 hsat
      simpa using h
    have hlll : ∀ j : Nat, (hj : j + 1 < cert.m) →
        d ⟨j, by omega⟩ ≤ d ⟨j + 1, hj⟩ + (W4_LLL_RHS : ℝ) / (S_NAT : ℝ) := by
      intro j hj
      have hstep := w4_lllStep_satisfied B hclean.ind hclean.lll hm hj
      unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt ptVal at hstep
      have hj0 : j < cert.m := by omega
      simp only [hj0, hj, ↓reduceDIte] at hstep
      have hscale_eq : (W4_SCALE : ℝ) = (S_NAT : ℝ) := by unfold W4_SCALE S_NAT; norm_num
      rw [hscale_eq] at hstep
      linarith
    constructor
    · -- Part 1: Quantization `DL` bound over all `t > 0`
      by_cases ht_small : t ≤ Real.exp ((cert.dlCutLo : ℝ) / (2 * (S_NAT : ℝ)))
      · have hsm := greedyP_small_t_bound ht d p hpHi
        have ht2 : t ^ 2 ≤ (expIntUpperFp cert.dlCutLo : ℝ) / (S_NAT : ℝ) := by
          have hsq := pow_le_pow_left₀ ht.le ht_small 2
          have hexp2 : (Real.exp ((cert.dlCutLo : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 =
              Real.exp ((cert.dlCutLo : ℝ) / (S_NAT : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hexp2] at hsq
          exact le_trans hsq (expIntUpperFp_sound cert.dlCutLo)
        have hloR : (cert.m : ℝ) * (expIntUpperFp cert.dlCutLo : ℝ) * (S_NAT : ℝ) ≤
            (cert.dlMaxNum : ℝ) * (cert.dlMaxNum : ℝ) := by
          have h' : (((cert.m : Int) * expIntUpperFp cert.dlCutLo * S_INT : Int) : ℝ) ≤
              (((cert.dlMaxNum : Int) * (cert.dlMaxNum : Int) : Int) : ℝ) := by exact_mod_cast hdlLoOk
          simp only [S_INT, S_NAT] at h' ⊢; push_cast at h' ⊢; linarith
        have hfin : (cert.m : ℝ) * ((expIntUpperFp cert.dlCutLo : ℝ) / (S_NAT : ℝ)) ≤
            ((cert.dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
          rw [← mul_div_assoc, div_pow, div_le_div_iff₀ hS (by positivity)]
          nlinarith
        exact le_trans hsm (le_trans (mul_le_mul_of_nonneg_left ht2 (by positivity)) hfin)
      · by_cases ht_mid : t < Real.exp ((cert.dlCutHi : ℝ) / (2 * (S_NAT : ℝ)))
        · exact checkDlChain_sound heps d hsum0 hsat hL hU hlll p hsumP hpHi hpLo
            cert.dlSlices cert.dlCutLo cert.dlCutHi hdlChainOk (le_of_not_ge ht_small) ht_mid
        · -- Tail `t ≥ exp(dlCutHi / (2S))`
          have ht_ge : Real.exp ((cert.dlTailCert.cut : ℝ) / (2 * (S_NAT : ℝ))) ≤ t := by
            rw [htailCut]; exact le_of_not_gt ht_mid
          have hε0 : (0 : ℝ) ≤ (cert.epsNum : ℝ) / (S_NAT : ℝ) := by positivity
          have hε1 : (cert.epsNum : ℝ) / (S_NAT : ℝ) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 4)]
            have : (4 : ℝ) * (cert.epsNum : ℝ) ≤ (S_NAT : ℝ) := by exact_mod_cast heps
            linarith
          have hsumP_le := greedyP_sum_bound ht hε0 hε1 d p hsumP hpHi hpLo
          have hcert := checkStrassenDlCert_sound cs cert.L cert.U cert.dlTailCert htailCert d hsum0 hsat hL hU hlll
          have hanti : (∑ i : Fin cert.m, psiG t (d i) / t ^ 2) ≤
              ∑ i : Fin cert.m, psiG (Real.exp ((cert.dlTailCert.cut : ℝ) / (2 * (S_NAT : ℝ)))) (d i) /
                (Real.exp ((cert.dlTailCert.cut : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 :=
            Finset.sum_le_sum fun i _ => psiG_div_sq_antitone (Real.exp_pos _) ht_ge (d i)
          have hmB : (∑ i : Fin cert.m, psiG t (d i) / t ^ 2) ≤ (cert.dlTailCert.mBound : ℝ) / (S_NAT : ℝ) :=
            le_trans hanti hcert
          have htailR : 4 * (((S_NAT : ℝ) + 2 * (cert.epsNum : ℝ)) * (cert.dlTailCert.mBound : ℝ)) ≤
              3 * (cert.B : ℝ) * (S_NAT : ℝ) * (S_NAT : ℝ) := by
            have h' : ((4 * ((S_INT + 2 * (cert.epsNum : Int)) * cert.dlTailCert.mBound) : Int) : ℝ) ≤
                ((3 * (cert.B : Int) * S_INT * S_INT : Int) : ℝ) := by exact_mod_cast htailLe
            simp only [S_INT, S_NAT] at h' ⊢; push_cast at h' ⊢; linarith
          have hle0 : (1 + 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ))) * (∑ i : Fin cert.m, psiG t (d i) / t ^ 2) -
              (3 / 4 : ℝ) * (cert.B : ℝ) ≤ 0 := by
            have h1e_nn : (0 : ℝ) ≤ 1 + 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ)) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hmB h1e_nn
            have hle' : (1 + 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ))) * ((cert.dlTailCert.mBound : ℝ) / (S_NAT : ℝ)) ≤
                (3 / 4 : ℝ) * (cert.B : ℝ) := by
              have hrew : (1 + 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ))) * ((cert.dlTailCert.mBound : ℝ) / (S_NAT : ℝ)) =
                  (((S_NAT : ℝ) + 2 * (cert.epsNum : ℝ)) * (cert.dlTailCert.mBound : ℝ)) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by
                field_simp [hS.ne']
              rw [hrew, div_le_iff₀ (by positivity)]
              have hasso : (3 : ℝ) * (cert.B : ℝ) * (S_NAT : ℝ) * (S_NAT : ℝ) = 4 * ((3 / 4 : ℝ) * (cert.B : ℝ) * ((S_NAT : ℝ) * (S_NAT : ℝ))) := by ring
              rw [hasso] at htailR
              linarith
            linarith
          exact le_trans (le_trans hsumP_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hle0)) (sq_nonneg _)
    · -- Part 2: Sampling `DX` bound over all `s > 0`
      by_cases hs_small : s ≤ Real.exp ((cert.dxVLo : ℝ) / (2 * (S_NAT : ℝ)))
      · have hsm := greedyE_small_s_bound hs d e heHi
        have hs2 : s ^ 2 ≤ (expIntUpperFp cert.dxVLo : ℝ) / (S_NAT : ℝ) := by
          have hsq := pow_le_pow_left₀ hs.le hs_small 2
          have hexp2 : (Real.exp ((cert.dxVLo : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 =
              Real.exp ((cert.dxVLo : ℝ) / (S_NAT : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hexp2] at hsq
          exact le_trans hsq (expIntUpperFp_sound cert.dxVLo)
        have hloR : (cert.m : ℝ) * (expIntUpperFp cert.dxVLo : ℝ) * (S_NAT : ℝ) ≤
            (cert.dxMaxNum : ℝ) * (cert.dxMaxNum : ℝ) := by
          have h' : (((cert.m : Int) * expIntUpperFp cert.dxVLo * S_INT : Int) : ℝ) ≤
              (((cert.dxMaxNum : Int) * (cert.dxMaxNum : Int) : Int) : ℝ) := by exact_mod_cast hdxLoOk
          simp only [S_INT, S_NAT] at h' ⊢; push_cast at h' ⊢; linarith
        have hfin : (cert.m : ℝ) * ((expIntUpperFp cert.dxVLo : ℝ) / (S_NAT : ℝ)) ≤
            ((cert.dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 := by
          rw [← mul_div_assoc, div_pow, div_le_div_iff₀ hS (by positivity)]
          nlinarith
        exact le_trans hsm (le_trans (mul_le_mul_of_nonneg_left hs2 (by positivity)) hfin)
      · -- `s > exp(dxVLo / (2S))`, and `s < exp(dxVHi / (2S))` unconditionally!
        set dxVHi : Int := (((cert.E : Int) * S_INT + (cert.m : Int) * S_INT + (cert.m : Int) * (cert.epsNum : Int)) *
            TWO_LN2_HI) / ((cert.m : Int) * S_INT) + 1
        have hs_lt : s < Real.exp ((dxVHi : ℝ) / (2 * (S_NAT : ℝ))) := by
          have h2log := greedyE_two_log_s_upper hm_pos d hsum0 e hsumE heLo
          have hln2_hi : 2 * Real.log 2 ≤ (TWO_LN2_HI : ℝ) / (S_NAT : ℝ) := two_log_two_bounds.2
          have hmR : (0 : ℝ) < (cert.m : ℝ) := by exact_mod_cast hm_pos
          have hnum_nn : 0 ≤ (cert.E : ℝ) / (cert.m : ℝ) + 1 + (cert.epsNum : ℝ) / (S_NAT : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hln2_hi hnum_nn
          have h2s_le : 2 * Real.log s ≤
              ((cert.E : ℝ) / (cert.m : ℝ) + 1 + (cert.epsNum : ℝ) / (S_NAT : ℝ)) * ((TWO_LN2_HI : ℝ) / (S_NAT : ℝ)) := by
            linarith
          have hdiv_lt : ((cert.E : ℝ) / (cert.m : ℝ) + 1 + (cert.epsNum : ℝ) / (S_NAT : ℝ)) *
              ((TWO_LN2_HI : ℝ) / (S_NAT : ℝ)) < (dxVHi : ℝ) / (S_NAT : ℝ) := by
            set A : Int := ((cert.E : Int) * S_INT + (cert.m : Int) * S_INT + (cert.m : Int) * (cert.epsNum : Int)) * TWO_LN2_HI
            set D : Int := (cert.m : Int) * S_INT
            have hD_pos : (0 : Int) < D := mul_pos (by exact_mod_cast hm_pos) (by unfold S_INT; decide)
            have hdiv_gt : (A : ℝ) < ((A / D + 1 : Int) : ℝ) * (D : ℝ) := by
              have hmod : A % D < D := Int.emod_lt_of_pos A hD_pos
              have heq := Int.mul_ediv_add_emod A D
              have hltI : A < (A / D + 1) * D := by nlinarith
              exact_mod_cast hltI
            have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
            have hA_eq : ((cert.E : ℝ) / (cert.m : ℝ) + 1 + (cert.epsNum : ℝ) / (S_NAT : ℝ)) *
                ((TWO_LN2_HI : ℝ) / (S_NAT : ℝ)) = (A : ℝ) / ((D : ℝ) * (S_NAT : ℝ)) := by
              simp only [A, D, S_INT, S_NAT]; push_cast; field_simp [hmR.ne']
            have hdx_eq : (dxVHi : ℝ) = ((A / D + 1 : Int) : ℝ) := rfl
            rw [hA_eq, hdx_eq, div_lt_div_iff₀ (by positivity) hS]
            nlinarith
          have hlog_lt : Real.log s < (dxVHi : ℝ) / (2 * (S_NAT : ℝ)) := by linarith
          have := Real.exp_lt_exp.mpr hlog_lt
          rwa [Real.exp_log hs] at this
        exact checkDxChain_sound heps d hsum0 hsat hL e hsumE heLo heHi
          cert.dxCerts cert.dxVLo dxVHi hdxChainOk (le_of_not_ge hs_small) hs_lt

end HermiteSVP.W4.CleanD

#print axioms HermiteSVP.W4.CleanD.buildCleanDConstraints_satisfied
#print axioms HermiteSVP.W4.CleanD.greedyP_sum_bound
#print axioms HermiteSVP.W4.CleanD.greedyE_sum_bound
#print axioms HermiteSVP.W4.CleanD.checkCoordBound_sound
#print axioms HermiteSVP.W4.CleanD.checkW4PrefixCert_sound
