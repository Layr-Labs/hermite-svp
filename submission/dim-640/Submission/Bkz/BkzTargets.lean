import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Wave7Prog

/-!
# Wave-7 Progressive Gauss–Seidel + Hadamard–Lovász Target Library (`β ∈ {46, 47, 48}`)

Certifies 15 world-record Hermite-SVP targets across `dim-64..1024` combining:
1. Exact Gauss–Seidel `O(k² / β²)` tour contraction (`bkzNGS`),
2. Two-stage progressive primal BKZ (`(β - 1, T₁) → (β, T₂)`),
3. Position-dependent Hadamard–Lovász determinant limb bounds (`hlLimbsAt`),
4. Tail-split Jacobi-Theta Poisson Summation enumeration bounds (`chernoffSpec_theta_{45..48}`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz.Targets

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.CoroutineExecution HermiteSVP.Bkz.Chernoff

/-! ## Section 1: Closed-Form Progressive Cycle/Space Helpers & Jacobi-Theta Rational Bridge -/

def sumRangeAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => sumRangeAux f n (acc + f n)

private theorem sumRangeAux_add (f : Nat → Nat) (n acc : Nat) :
    sumRangeAux f n acc = acc + sumRangeAux f n 0 := by
  induction n generalizing acc with
  | zero => simp [sumRangeAux]
  | succ n ih =>
    unfold sumRangeAux
    rw [ih (acc + f n), ih (0 + f n)]
    omega

private theorem sum_range_eq_sumRangeAux (f : Nat → Nat) (n : Nat) :
    ∑ i ∈ Finset.range n, f i = sumRangeAux f n 0 := by
  induction n with
  | zero => simp [sumRangeAux]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change sumRangeAux f n 0 + f n = sumRangeAux f n (0 + f n)
    rw [sumRangeAux_add f n (0 + f n)]
    omega

def exactPosStepUpper (cfg : BkzConfig) (maxDim activeBeta nodeFull nodeTail pos : Nat) : Nat :=
  let coreHi := 805782724422417952356658250755
  let L := hlLimbsAt maxDim (min (pos + activeBeta) maxDim)
  let nUB := if pos + activeBeta ≤ maxDim then nodeFull else nodeTail
  enumCyclesBoundOf cfg L nUB + insertCyclesCap cfg + coreHi + 64

def exactTourUpper (cfg : BkzConfig) (maxDim activeBeta nodeFull nodeTail : Nat) : Nat :=
  sumRangeAux (exactPosStepUpper cfg maxDim activeBeta nodeFull nodeTail) (maxDim - 1) 0 + 20

def exactProgCyclesUpper (cfg : BkzConfig) (maxDim node1 node2 : Nat) : Nat :=
  let coreHi := 805782724422417952356658250755
  coreHi + 38 +
  cfg.tours1 * exactTourUpper cfg maxDim (cfg.beta - 1) node1 node1 +
  (cfg.tours - cfg.tours1) * exactTourUpper cfg maxDim cfg.beta node2 node1 + 300002

theorem bkzProgTotalCyclesCap_le_exact (cfg : BkzConfig) (maxDim node1 node2 : Nat) :
    bkzProgTotalCyclesCap cfg maxDim node1 node2 ≤ exactProgCyclesUpper cfg maxDim node1 node2 := by
  have hcore : CellRiscv64.coreBudget ≤ 805782724422417952356658250755 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  have htour : ∀ activeBeta nf nt,
      tourCapStage cfg maxDim activeBeta nf nt ≤ exactTourUpper cfg maxDim activeBeta nf nt := by
    intro activeBeta nf nt
    unfold tourCapStage exactTourUpper
    rw [← sum_range_eq_sumRangeAux]
    have hsum :
        ∑ pos ∈ Finset.range (maxDim - 1), posStepCapAt cfg maxDim activeBeta nf nt pos ≤
        ∑ pos ∈ Finset.range (maxDim - 1), exactPosStepUpper cfg maxDim activeBeta nf nt pos := by
      refine Finset.sum_le_sum fun pos _ => ?_
      unfold posStepCapAt posStepCapL exactPosStepUpper
      dsimp only
      omega
    omega
  unfold bkzProgTotalCyclesCap exactProgCyclesUpper
  dsimp only
  have h1 := Nat.mul_le_mul_left cfg.tours1 (htour (cfg.beta - 1) node1 node1)
  have h2 := Nat.mul_le_mul_left (cfg.tours - cfg.tours1) (htour cfg.beta node2 node1)
  omega

private theorem exp_nat_le (k : Nat) (B : Rat)
    (hB : ((27182818286 / 10000000000 : Rat) ^ k) ≤ B) :
    Real.exp (k : ℝ) ≤ (B : ℝ) := by
  have he : Real.exp 1 ≤ ((27182818286 / 10000000000 : Rat) : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hk]
  have hpow : (Real.exp 1) ^ k ≤ (((27182818286 / 10000000000 : Rat) : ℝ)) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he k
  have hBR : (((27182818286 / 10000000000 : Rat) : ℝ)) ^ k ≤ (B : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hB
    simpa only [Rat.cast_pow] using h'
  exact hpow.trans hBR

private theorem exp12_ge_160000 : (160000 : ℝ) ≤ Real.exp 12 := by
  have h1 : ((160000 : Rat) : ℝ) ≤ ((expLowerScaled 8 4 12 : Rat) : ℝ) := by
    exact_mod_cast (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial] :
      (160000 : Rat) ≤ expLowerScaled 8 4 12)
  have h2 := expLowerScaled_le_exp (by norm_num : (0 : Rat) ≤ 12) 8 4
  exact h1.trans (by simpa using h2)

private theorem pi_lo_gt : ((3141592 / 1000000 : Rat) : ℝ) < Real.pi := by
  have := Real.pi_gt_d20; norm_num at this ⊢; linarith

private theorem pi_hi_lt : Real.pi < ((3141593 / 1000000 : Rat) : ℝ) := by
  have := Real.pi_lt_d20; norm_num at this ⊢; linarith

private theorem theta3_le_direct_cert {cNat u fn : Nat} (hc : 0 < cNat)
    (hE1 : (1 : Rat) < expLowerScaled 8 2 ((cNat : Rat) * ((37 / 50 : Rat) ^ u)))
    (hbd : 1 + 2 * (expLowerScaled 8 2 ((cNat : Rat) * ((37 / 50 : Rat) ^ u))) ^ 2 /
        ((expLowerScaled 8 2 ((cNat : Rat) * ((37 / 50 : Rat) ^ u))) ^ 3 - 1) ≤ (fn : Rat) / 4096) :
    theta3 (((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((fn : Rat) / 4096 : Rat) : ℝ) := by
  set aQ : Rat := (cNat : Rat) * ((37 / 50 : Rat) ^ u)
  set EQ : Rat := expLowerScaled 8 2 aQ
  have haQ_pos : (0 : Rat) < aQ := by
    have hcQ : (0 : Rat) < (cNat : Rat) := by exact_mod_cast hc
    positivity
  have haR_eq : (aQ : ℝ) = ((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u) := by
    simp [aQ]
  have haR_pos : 0 < (aQ : ℝ) := by exact_mod_cast haQ_pos
  have hE_le : (EQ : ℝ) ≤ Real.exp (aQ : ℝ) := expLowerScaled_le_exp haQ_pos.le 8 2
  have h1 := theta3_le_of_exp_lower haR_pos (by exact_mod_cast hE1) hE_le
  have hbdR : 1 + 2 * (EQ : ℝ) ^ 2 / ((EQ : ℝ) ^ 3 - 1) ≤ (((fn : Rat) / 4096 : Rat) : ℝ) := by
    have hc' := (Rat.cast_le (K := ℝ)).mpr hbd
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub,
      Rat.cast_one, Rat.cast_ofNat] using hc'
  rw [← haR_eq]
  exact h1.trans hbdR

private theorem sqrt_pi_mul_fac_le {cNat u fnum fn : Nat} (hc : 0 < cNat)
    (hsq : 3141593 * fnum ^ 2 * 4096 ^ 2 * 50 ^ u ≤ 1000000 * 65536 ^ 2 * cNat * fn ^ 2 * 37 ^ u) :
    Real.sqrt (Real.pi / (((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u))) * ((fnum : ℝ) / 65536) ≤
      (((fn : Rat) / 4096 : Rat) : ℝ) := by
  have hcR : (0 : ℝ) < (cNat : ℝ) := by exact_mod_cast hc
  have haR : 0 < ((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u) := by push_cast; positivity
  have hpi : Real.pi ≤ (3141593 : ℝ) / 1000000 := by
    have := pi_hi_lt; push_cast at this; linarith
  have hrhs_nn : (0 : ℝ) ≤ (fn : ℝ) / 4096 := by positivity
  have hfac_nn : (0 : ℝ) ≤ (fnum : ℝ) / 65536 := by positivity
  have hsqR : (3141593 : ℝ) * (fnum : ℝ) ^ 2 * 4096 ^ 2 * 50 ^ u ≤
      1000000 * 65536 ^ 2 * (cNat : ℝ) * (fn : ℝ) ^ 2 * 37 ^ u := by
    exact_mod_cast hsq
  have hle_sq : (Real.sqrt (Real.pi / (((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u))) * ((fnum : ℝ) / 65536)) ^ 2 ≤
      ((fn : ℝ) / 4096) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le haR.le)]
    have hpi_div : Real.pi / (((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤
        ((3141593 : ℝ) / 1000000) / ((cNat : ℝ) * (((37 : ℝ) / 50) ^ u)) := by
      push_cast
      exact div_le_div_of_nonneg_right hpi (by positivity)
    refine (mul_le_mul_of_nonneg_right hpi_div (sq_nonneg _)).trans ?_
    have h37 : (0 : ℝ) < (37 : ℝ) ^ u := by positivity
    have h50 : (0 : ℝ) < (50 : ℝ) ^ u := by positivity
    rw [div_pow, div_pow, div_pow, le_div_iff₀ (by positivity)]
    have hsimp : (3141593 : ℝ) / 1000000 / ((cNat : ℝ) * (37 ^ u / 50 ^ u)) * ((fnum : ℝ) ^ 2 / 65536 ^ 2) * 4096 ^ 2 =
        (3141593 * (fnum : ℝ) ^ 2 * 4096 ^ 2 * 50 ^ u) / (1000000 * 65536 ^ 2 * (cNat : ℝ) * 37 ^ u) := by
      field_simp [hcR.ne', h37.ne', h50.ne']
    rw [hsimp, div_le_iff₀ (by positivity)]
    linarith
  have hfinal := le_of_sq_le_sq hle_sq hrhs_nn
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hfinal

private theorem theta3_le_dual_mid_cert {cNat u fnum fn : Nat} (hc : 0 < cNat)
    (hE1 : (1 : Rat) < expLowerScaled 8 2 ((3141592 / 1000000 : Rat) ^ 2 / ((cNat : Rat) * ((37 / 50 : Rat) ^ u))))
    (hfac : 1 + 2 * (expLowerScaled 8 2 ((3141592 / 1000000 : Rat) ^ 2 / ((cNat : Rat) * ((37 / 50 : Rat) ^ u)))) ^ 2 /
        ((expLowerScaled 8 2 ((3141592 / 1000000 : Rat) ^ 2 / ((cNat : Rat) * ((37 / 50 : Rat) ^ u)))) ^ 3 - 1) ≤
        (fnum : Rat) / 65536)
    (hsq : 3141593 * fnum ^ 2 * 4096 ^ 2 * 50 ^ u ≤ 1000000 * 65536 ^ 2 * cNat * fn ^ 2 * 37 ^ u) :
    theta3 (((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((fn : Rat) / 4096 : Rat) : ℝ) := by
  set aQ : Rat := (cNat : Rat) * ((37 / 50 : Rat) ^ u)
  set dargQ : Rat := (3141592 / 1000000 : Rat) ^ 2 / aQ
  set EQ : Rat := expLowerScaled 8 2 dargQ
  have haQ_pos : (0 : Rat) < aQ := by
    have hcQ : (0 : Rat) < (cNat : Rat) := by exact_mod_cast hc
    positivity
  have haR_eq : (aQ : ℝ) = ((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u) := by simp [aQ]
  have haR_pos : 0 < (aQ : ℝ) := by exact_mod_cast haQ_pos
  have hdarg_le : (dargQ : ℝ) ≤ Real.pi ^ 2 / (aQ : ℝ) := by
    have hpi : ((3141592 / 1000000 : Rat) : ℝ) ≤ Real.pi := pi_lo_gt.le
    have hsq_pi : (((3141592 / 1000000 : Rat) : ℝ)) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpi 2
    have hd_eq : (dargQ : ℝ) = (((3141592 / 1000000 : Rat) : ℝ)) ^ 2 / (aQ : ℝ) := by
      simp [dargQ]
    rw [hd_eq]
    exact div_le_div_of_nonneg_right hsq_pi haR_pos.le
  have hE_le : (EQ : ℝ) ≤ Real.exp (Real.pi ^ 2 / (aQ : ℝ)) :=
    (expLowerScaled_le_exp (by positivity : (0 : Rat) ≤ dargQ) 8 2).trans (Real.exp_le_exp.mpr hdarg_le)
  have h1 := theta3_le_dual_of_exp_lower haR_pos (le_refl (Real.sqrt (Real.pi / (aQ : ℝ))))
    (by exact_mod_cast hE1) hE_le
  have hfacR : 1 + 2 * (EQ : ℝ) ^ 2 / ((EQ : ℝ) ^ 3 - 1) ≤ (fnum : ℝ) / 65536 := by
    have hc' := (Rat.cast_le (K := ℝ)).mpr hfac
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hc'
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hfacR (Real.sqrt_nonneg _))
  rw [haR_eq] at h2
  exact h2.trans (sqrt_pi_mul_fac_le hc hsq)

private theorem theta3_le_dual_tail_cert {cNat u fn : Nat} (hc : 0 < cNat)
    (h12 : 12 * cNat * 37 ^ u * 1000000 ^ 2 ≤ 3141592 ^ 2 * 50 ^ u)
    (hsq : 3141593 * 65537 ^ 2 * 4096 ^ 2 * 50 ^ u ≤ 1000000 * 65536 ^ 2 * cNat * fn ^ 2 * 37 ^ u) :
    theta3 (((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((fn : Rat) / 4096 : Rat) : ℝ) := by
  set aR : ℝ := ((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)
  have hcR : (0 : ℝ) < (cNat : ℝ) := by exact_mod_cast hc
  have haR_pos : 0 < aR := by dsimp [aR]; push_cast; positivity
  have h12_le : (12 : ℝ) ≤ Real.pi ^ 2 / aR := by
    have hpi : (3141592 : ℝ) / 1000000 ≤ Real.pi := by have := pi_lo_gt; push_cast at this; linarith
    have hsq_pi : ((3141592 : ℝ) / 1000000) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpi 2
    have h12R : (12 : ℝ) * (cNat : ℝ) * 37 ^ u * 1000000 ^ 2 ≤ 3141592 ^ 2 * 50 ^ u := by
      exact_mod_cast h12
    have hle1 : (12 : ℝ) * aR ≤ ((3141592 : ℝ) / 1000000) ^ 2 := by
      dsimp [aR]; push_cast
      have h50 : (0 : ℝ) < (50 : ℝ) ^ u := by positivity
      rw [div_pow, div_pow, le_div_iff₀ (by positivity)]
      have : 12 * ((cNat : ℝ) * (37 ^ u / 50 ^ u)) * 1000000 ^ 2 =
          (12 * (cNat : ℝ) * 37 ^ u * 1000000 ^ 2) / 50 ^ u := by ring
      rw [this, div_le_iff₀ h50]
      linarith
    rw [le_div_iff₀ haR_pos]
    exact hle1.trans hsq_pi
  have hE_le : (160000 : ℝ) ≤ Real.exp (Real.pi ^ 2 / aR) :=
    exp12_ge_160000.trans (Real.exp_le_exp.mpr h12_le)
  have h1 := theta3_le_dual_of_exp_lower haR_pos (le_refl (Real.sqrt (Real.pi / aR)))
    (by norm_num : (1 : ℝ) < 160000) hE_le
  have hfacR : 1 + 2 * (160000 : ℝ) ^ 2 / ((160000 : ℝ) ^ 3 - 1) ≤ (65537 : ℝ) / 65536 := by
    norm_num
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hfacR (Real.sqrt_nonneg _))
  exact h2.trans (sqrt_pi_mul_fac_le hc hsq)

private def chernoffHNat4096 (fn : Nat → Nat) : Nat → Nat
  | 0 => 4096
  | 1 => 4096
  | u + 2 => 4096 + (fn (u + 1) * chernoffHNat4096 fn (u + 1) + 4095) / 4096

private def chernoffSNat4096 (fn : Nat → Nat) : Nat → Nat
  | 0 => 8192
  | u + 1 => 8192 + chernoffSNat4096 fn u + ((fn (u + 1) - 4096) * chernoffHNat4096 fn (u + 1) + 4095) / 4096

private theorem chernoffH4096_le_nat (fn : Nat → Nat) :
    ∀ u, chernoffH (fun k => (fn k : Rat) / 4096) u ≤ (chernoffHNat4096 fn u : Rat) / 4096
  | 0 => by simp [chernoffH, chernoffHNat4096]
  | 1 => by simp [chernoffH, chernoffHNat4096]
  | u + 2 => by
    unfold chernoffH chernoffHNat4096
    have ih := chernoffH4096_le_nat fn (u + 1)
    have hmul : ((fn (u + 1) : Rat) / 4096) *
        chernoffH (fun k => (fn k : Rat) / 4096) (u + 1) ≤
        ((fn (u + 1) : Rat) / 4096) * ((chernoffHNat4096 fn (u + 1) : Rat) / 4096) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hdiv : fn (u + 1) * chernoffHNat4096 fn (u + 1) ≤
        4096 * ((fn (u + 1) * chernoffHNat4096 fn (u + 1) + 4095) / 4096) := by omega
    have hdivQ : ((fn (u + 1) * chernoffHNat4096 fn (u + 1) : Nat) : Rat) ≤
        ((4096 * ((fn (u + 1) * chernoffHNat4096 fn (u + 1) + 4095) / 4096) : Nat) : Rat) := by
      exact_mod_cast hdiv
    push_cast at hdivQ ⊢
    linarith

private theorem chernoffS4096_le_nat (fn : Nat → Nat) :
    ∀ u, (∀ k ≤ u, 4096 ≤ fn k) →
      chernoffS (fun k => (fn k : Rat) / 4096)
        (fun k => if 4096 ≤ fn k then ((fn k - 4096 : Nat) : Rat) / 8192 else 0) u ≤
      (chernoffSNat4096 fn u : Rat) / 8192
  | 0, _ => by simp [chernoffS, chernoffSNat4096]
  | u + 1, hge => by
    unfold chernoffS chernoffSNat4096
    have ihS := chernoffS4096_le_nat fn u (fun k hk => hge k (by omega))
    have ihH := chernoffH4096_le_nat fn (u + 1)
    have hge1 : 4096 ≤ fn (u + 1) := hge (u + 1) le_rfl
    rw [ite_eq_left hge1]
    have hmul : (((fn (u + 1) - 4096 : Nat) : Rat) / 8192) *
        chernoffH (fun k => (fn k : Rat) / 4096) (u + 1) ≤
        (((fn (u + 1) - 4096 : Nat) : Rat) / 8192) * ((chernoffHNat4096 fn (u + 1) : Rat) / 4096) :=
      mul_le_mul_of_nonneg_left ihH (by positivity)
    have hdiv : (fn (u + 1) - 4096) * chernoffHNat4096 fn (u + 1) ≤
        4096 * (((fn (u + 1) - 4096) * chernoffHNat4096 fn (u + 1) + 4095) / 4096) := by omega
    have hdivQ : (((fn (u + 1) - 4096) * chernoffHNat4096 fn (u + 1) : Nat) : Rat) ≤
        ((4096 * (((fn (u + 1) - 4096) * chernoffHNat4096 fn (u + 1) + 4095) / 4096) : Nat) : Rat) := by
      exact_mod_cast hdiv
    push_cast at hdivQ ⊢
    linarith

private theorem mkSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 1024) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (21592 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem mkTargetCertProg {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {cfg : BkzConfig}
    (ch1 : ChernoffSpec (cfg.beta - 1)) (ch2 : ChernoffSpec cfg.beta)
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ3 : 3 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1_lt : cfg.tours1 < cfg.tours) (htours_lt : cfg.tours < 2048)
    (hW : exactProgCyclesUpper cfg maxDim ch1.nodeUB ch2.nodeUB ≤ cycleBound)
    (hmu_anti : muBeta gammaBarRatBlich cfg.beta ≤ muBeta gammaBarRatBlich (cfg.beta - 1))
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) j (cfg.beta - 1) cfg.tours1 cfg.beta (cfg.tours - cfg.tours1) ≤
        (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 544) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_prog hdim hcyc hmult hs ch1 ch2 hβ3 hβ48 htours1_lt htours_lt
    ((bkzProgTotalCyclesCap_le_exact cfg maxDim ch1.nodeUB ch2.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hprog =>
      progBkzRunRel_hermiteShortVector_blich_gs hkn (by omega) hβ48 hmu_anti (by omega)
        gammaNum gammaDen hgamma bas hdet bOut hprog)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

/-! ## Section 2: Jacobi-Theta Poisson `ChernoffSpec`s (`β ∈ {45, 46, 47, 48}`) -/
private def fZNum_19 : Nat → Nat
  | 0 => 4097 | 1 => 4097 | 2 => 4097 | 3 => 4100 | 4 => 4124 | 5 => 4217 | 6 => 4458 | 7 => 4911
  | 8 => 5589 | 9 => 6463 | 10 => 7507 | 11 => 8726 | 12 => 10144 | 13 => 11792 | 14 => 13708 | 15 => 15935
  | 16 => 18523 | 17 => 21533 | 18 => 25032 | 19 => 29099 | 20 => 33826 | 21 => 39322 | 22 => 45711 | 23 => 53138
  | 24 => 61771 | 25 => 71808 | 26 => 83475 | 27 => 97037 | 28 => 112804 | 29 => 131131 | 30 => 152437 | 31 => 177204
  | 32 => 205996 | 33 => 239465 | 34 => 278372 | 35 => 323601 | 36 => 376179 | 37 => 437299 | 38 => 508350 | 39 => 590944
  | 40 => 686959 | 41 => 798573 | 42 => 928322 | 43 => 1079153 | 44 => 1254490 | 45 => 1458314 | _ => 4096

private def tailCheck_19 (u : Nat) : Bool :=
  decide (12 * 19 * 37 ^ u * 1000000 ^ 2 ≤ 3141592 ^ 2 * 50 ^ u) &&
  decide (3141593 * 65537 ^ 2 * 4096 ^ 2 * 50 ^ u ≤ 1000000 * 65536 ^ 2 * 19 * (fZNum_19 u) ^ 2 * 37 ^ u)

private theorem tailCheck_19_all : (List.range 35).all (fun j => tailCheck_19 (j + 11)) = true := by decide

private theorem fZNum_19_ge_lt : (List.range 46).all (fun u => decide (4096 ≤ fZNum_19 u)) = true := by decide

private theorem fZNum_19_ge (u : Nat) (hu : u < 46) : 4096 ≤ fZNum_19 u := by
  have h := List.all_eq_true.mp fZNum_19_ge_lt u (List.mem_range.mpr hu)
  exact of_decide_eq_true h

private theorem theta3_le_fZ_19 (u : Nat) (hu : u < 46) :
    theta3 (((19 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((fZNum_19 u : Rat) / 4096 : Rat) : ℝ) := by
  by_cases htail : 11 ≤ u
  · have hmem : u - 11 ∈ List.range 35 := List.mem_range.mpr (by omega)
    have hchk := List.all_eq_true.mp tailCheck_19_all (u - 11) hmem
    rw [show u - 11 + 11 = u by omega] at hchk
    simp only [tailCheck_19, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact theta3_le_dual_tail_cert (cNat := 19) (u := u) (fn := fZNum_19 u) (by decide) hchk.1 hchk.2
  · interval_cases u

    · exact theta3_le_direct_cert (cNat := 19) (u := 0) (fn := 4097) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 19) (u := 1) (fn := 4097) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 19) (u := 2) (fn := 4097) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 19) (u := 3) (fn := 4100) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 19) (u := 4) (fn := 4124) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 19) (u := 5) (fn := 4217) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 19) (u := 6) (fn := 4458) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_dual_mid_cert (cNat := 19) (u := 7) (fnum := 67360) (fn := 4911) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 19) (u := 8) (fnum := 65943) (fn := 5589) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 19) (u := 9) (fnum := 65590) (fn := 6463) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 19) (u := 10) (fnum := 65540) (fn := 7507) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)


private def fZ_th_19 (u : Nat) : Rat := (fZNum_19 u : Rat) / 4096
private def fP_th_19 (u : Nat) : Rat := if 4096 ≤ fZNum_19 u then ((fZNum_19 u - 4096 : Nat) : Rat) / 8192 else 0

private theorem exp_19_le : Real.exp (((19 : Rat) : ℝ)) ≤ ((178482302 : Rat) : ℝ) := by
  simpa using exp_nat_le 19 178482302 (by norm_num)


private theorem chernoffS_th_19_44_le :
    (178482302 : Rat) * chernoffS fZ_th_19 fP_th_19 44 ≤ (2950039265250135292136336241796714263891797317697591542046 : Rat) := by
  have hS : chernoffS fZ_th_19 fP_th_19 44 ≤ (chernoffSNat4096 fZNum_19 44 : Rat) / 8192 :=
    chernoffS4096_le_nat fZNum_19 44 (fun k hk => fZNum_19_ge k (by omega))
  have hNat : 178482302 * chernoffSNat4096 fZNum_19 44 ≤ 8192 * 2950039265250135292136336241796714263891797317697591542046 := by decide
  have hNatQ : ((178482302 * chernoffSNat4096 fZNum_19 44 : Nat) : Rat) ≤ ((8192 * 2950039265250135292136336241796714263891797317697591542046 : Nat) : Rat) := by
    exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_theta_45 : ChernoffSpec 45 where
  c := 19
  hc_pos := by decide
  fZ := fZ_th_19
  fP := fP_th_19
  hfZ_nn := fun u => by unfold fZ_th_19; positivity
  hfP_nn := fun u => by unfold fP_th_19; split_ifs <;> positivity
  hfZ := fun u hu => theta3_le_fZ_19 u (by omega)
  hfP := fun u hu => by
    have hz := theta3_le_fZ_19 u (by omega)
    have hge := fZNum_19_ge u (by omega)
    unfold fP_th_19
    rw [ite_eq_left hge]
    push_cast at hz ⊢
    rw [Nat.cast_sub hge]
    push_cast
    linarith
  nodeUB := 2950039265250135292136336241796714263891797317697591542046
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ_th_19 fP_th_19 44 : ℝ) := by
      have h1 := chernoffS_ge_one fZ_th_19 fP_th_19
        (fun u => by unfold fZ_th_19; positivity)
        (fun u => by unfold fP_th_19; split_ifs <;> positivity) 44
      have h1R : (1 : ℝ) ≤ (chernoffS fZ_th_19 fP_th_19 44 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul := mul_le_mul_of_nonneg_right exp_19_le hSnn
    have hrat : ((178482302 : Rat) : ℝ) * (chernoffS fZ_th_19 fP_th_19 44 : ℝ) ≤ ((2950039265250135292136336241796714263891797317697591542046 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_th_19_44_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat


private theorem chernoffS_th_19_45_le :
    (178482302 : Rat) * chernoffS fZ_th_19 fP_th_19 45 ≤ (1050313369400387157816530529814339249275659793348390214648431 : Rat) := by
  have hS : chernoffS fZ_th_19 fP_th_19 45 ≤ (chernoffSNat4096 fZNum_19 45 : Rat) / 8192 :=
    chernoffS4096_le_nat fZNum_19 45 (fun k hk => fZNum_19_ge k (by omega))
  have hNat : 178482302 * chernoffSNat4096 fZNum_19 45 ≤ 8192 * 1050313369400387157816530529814339249275659793348390214648431 := by decide
  have hNatQ : ((178482302 * chernoffSNat4096 fZNum_19 45 : Nat) : Rat) ≤ ((8192 * 1050313369400387157816530529814339249275659793348390214648431 : Nat) : Rat) := by
    exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_theta_46 : ChernoffSpec 46 where
  c := 19
  hc_pos := by decide
  fZ := fZ_th_19
  fP := fP_th_19
  hfZ_nn := fun u => by unfold fZ_th_19; positivity
  hfP_nn := fun u => by unfold fP_th_19; split_ifs <;> positivity
  hfZ := fun u hu => theta3_le_fZ_19 u (by omega)
  hfP := fun u hu => by
    have hz := theta3_le_fZ_19 u (by omega)
    have hge := fZNum_19_ge u (by omega)
    unfold fP_th_19
    rw [ite_eq_left hge]
    push_cast at hz ⊢
    rw [Nat.cast_sub hge]
    push_cast
    linarith
  nodeUB := 1050313369400387157816530529814339249275659793348390214648431
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ_th_19 fP_th_19 45 : ℝ) := by
      have h1 := chernoffS_ge_one fZ_th_19 fP_th_19
        (fun u => by unfold fZ_th_19; positivity)
        (fun u => by unfold fP_th_19; split_ifs <;> positivity) 45
      have h1R : (1 : ℝ) ≤ (chernoffS fZ_th_19 fP_th_19 45 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul := mul_le_mul_of_nonneg_right exp_19_le hSnn
    have hrat : ((178482302 : Rat) : ℝ) * (chernoffS fZ_th_19 fP_th_19 45 : ℝ) ≤ ((1050313369400387157816530529814339249275659793348390214648431 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_th_19_45_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat

private def fZNum_20 : Nat → Nat
  | 0 => 4097 | 1 => 4097 | 2 => 4097 | 3 => 4099 | 4 => 4117 | 5 => 4193 | 6 => 4403 | 7 => 4818
  | 8 => 5459 | 9 => 6301 | 10 => 7317 | 11 => 8505 | 12 => 9887 | 13 => 11493 | 14 => 13360 | 15 => 15531
  | 16 => 18054 | 17 => 20988 | 18 => 24398 | 19 => 28362 | 20 => 32970 | 21 => 38326 | 22 => 44554 | 23 => 51792
  | 24 => 60207 | 25 => 69990 | 26 => 81361 | 27 => 94580 | 28 => 109947 | 29 => 127811 | 30 => 148577 | 31 => 172717
  | 32 => 200780 | 33 => 233402 | 34 => 271324 | 35 => 315408 | 36 => 366654 | 37 => 426226 | 38 => 495478 | 39 => 575981
  | 40 => 669565 | 41 => 778353 | 42 => 904817 | 43 => 1051828 | 44 => 1222725 | 45 => 1421389 | 46 => 1652331 | 47 => 1920796 | _ => 4096

private def tailCheck_20 (u : Nat) : Bool :=
  decide (12 * 20 * 37 ^ u * 1000000 ^ 2 ≤ 3141592 ^ 2 * 50 ^ u) &&
  decide (3141593 * 65537 ^ 2 * 4096 ^ 2 * 50 ^ u ≤ 1000000 * 65536 ^ 2 * 20 * (fZNum_20 u) ^ 2 * 37 ^ u)

private theorem tailCheck_20_all : (List.range 37).all (fun j => tailCheck_20 (j + 11)) = true := by decide

private theorem fZNum_20_ge_lt : (List.range 48).all (fun u => decide (4096 ≤ fZNum_20 u)) = true := by decide

private theorem fZNum_20_ge (u : Nat) (hu : u < 48) : 4096 ≤ fZNum_20 u := by
  have h := List.all_eq_true.mp fZNum_20_ge_lt u (List.mem_range.mpr hu)
  exact of_decide_eq_true h

private theorem theta3_le_fZ_20 (u : Nat) (hu : u < 48) :
    theta3 (((20 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((fZNum_20 u : Rat) / 4096 : Rat) : ℝ) := by
  by_cases htail : 11 ≤ u
  · have hmem : u - 11 ∈ List.range 37 := List.mem_range.mpr (by omega)
    have hchk := List.all_eq_true.mp tailCheck_20_all (u - 11) hmem
    rw [show u - 11 + 11 = u by omega] at hchk
    simp only [tailCheck_20, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact theta3_le_dual_tail_cert (cNat := 20) (u := u) (fn := fZNum_20 u) (by decide) hchk.1 hchk.2
  · interval_cases u

    · exact theta3_le_direct_cert (cNat := 20) (u := 0) (fn := 4097) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 20) (u := 1) (fn := 4097) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 20) (u := 2) (fn := 4097) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 20) (u := 3) (fn := 4099) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 20) (u := 4) (fn := 4117) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 20) (u := 5) (fn := 4193) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 20) (u := 6) (fn := 4403) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_dual_mid_cert (cNat := 20) (u := 7) (fnum := 67795) (fn := 4818) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 20) (u := 8) (fnum := 66079) (fn := 5459) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 20) (u := 9) (fnum := 65616) (fn := 6301) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 20) (u := 10) (fnum := 65542) (fn := 7317) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)


private def fZ_th_20 (u : Nat) : Rat := (fZNum_20 u : Rat) / 4096
private def fP_th_20 (u : Nat) : Rat := if 4096 ≤ fZNum_20 u then ((fZNum_20 u - 4096 : Nat) : Rat) / 8192 else 0

private theorem exp_20_le : Real.exp (((20 : Rat) : ℝ)) ≤ ((485165196 : Rat) : ℝ) := by
  simpa using exp_nat_le 20 485165196 (by norm_num)


private theorem chernoffS_th_20_46_le :
    (485165196 : Rat) * chernoffS fZ_th_20 fP_th_20 46 ≤ (426914760632779911169943166698532997840839997432146100808376854 : Rat) := by
  have hS : chernoffS fZ_th_20 fP_th_20 46 ≤ (chernoffSNat4096 fZNum_20 46 : Rat) / 8192 :=
    chernoffS4096_le_nat fZNum_20 46 (fun k hk => fZNum_20_ge k (by omega))
  have hNat : 485165196 * chernoffSNat4096 fZNum_20 46 ≤ 8192 * 426914760632779911169943166698532997840839997432146100808376854 := by decide
  have hNatQ : ((485165196 * chernoffSNat4096 fZNum_20 46 : Nat) : Rat) ≤ ((8192 * 426914760632779911169943166698532997840839997432146100808376854 : Nat) : Rat) := by
    exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_theta_47 : ChernoffSpec 47 where
  c := 20
  hc_pos := by decide
  fZ := fZ_th_20
  fP := fP_th_20
  hfZ_nn := fun u => by unfold fZ_th_20; positivity
  hfP_nn := fun u => by unfold fP_th_20; split_ifs <;> positivity
  hfZ := fun u hu => theta3_le_fZ_20 u (by omega)
  hfP := fun u hu => by
    have hz := theta3_le_fZ_20 u (by omega)
    have hge := fZNum_20_ge u (by omega)
    unfold fP_th_20
    rw [ite_eq_left hge]
    push_cast at hz ⊢
    rw [Nat.cast_sub hge]
    push_cast
    linarith
  nodeUB := 426914760632779911169943166698532997840839997432146100808376854
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ_th_20 fP_th_20 46 : ℝ) := by
      have h1 := chernoffS_ge_one fZ_th_20 fP_th_20
        (fun u => by unfold fZ_th_20; positivity)
        (fun u => by unfold fP_th_20; split_ifs <;> positivity) 46
      have h1R : (1 : ℝ) ≤ (chernoffS fZ_th_20 fP_th_20 46 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul := mul_le_mul_of_nonneg_right exp_20_le hSnn
    have hrat : ((485165196 : Rat) : ℝ) * (chernoffS fZ_th_20 fP_th_20 46 : ℝ) ≤ ((426914760632779911169943166698532997840839997432146100808376854 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_th_20_46_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat


private theorem chernoffS_th_20_47_le :
    (485165196 : Rat) * chernoffS fZ_th_20 fP_th_20 47 ≤ (200199258926855742738179237017059420927903833913006953124337244377 : Rat) := by
  have hS : chernoffS fZ_th_20 fP_th_20 47 ≤ (chernoffSNat4096 fZNum_20 47 : Rat) / 8192 :=
    chernoffS4096_le_nat fZNum_20 47 (fun k hk => fZNum_20_ge k (by omega))
  have hNat : 485165196 * chernoffSNat4096 fZNum_20 47 ≤ 8192 * 200199258926855742738179237017059420927903833913006953124337244377 := by decide
  have hNatQ : ((485165196 * chernoffSNat4096 fZNum_20 47 : Nat) : Rat) ≤ ((8192 * 200199258926855742738179237017059420927903833913006953124337244377 : Nat) : Rat) := by
    exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_theta_48 : ChernoffSpec 48 where
  c := 20
  hc_pos := by decide
  fZ := fZ_th_20
  fP := fP_th_20
  hfZ_nn := fun u => by unfold fZ_th_20; positivity
  hfP_nn := fun u => by unfold fP_th_20; split_ifs <;> positivity
  hfZ := fun u hu => theta3_le_fZ_20 u (by omega)
  hfP := fun u hu => by
    have hz := theta3_le_fZ_20 u (by omega)
    have hge := fZNum_20_ge u (by omega)
    unfold fP_th_20
    rw [ite_eq_left hge]
    push_cast at hz ⊢
    rw [Nat.cast_sub hge]
    push_cast
    linarith
  nodeUB := 200199258926855742738179237017059420927903833913006953124337244377
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ_th_20 fP_th_20 47 : ℝ) := by
      have h1 := chernoffS_ge_one fZ_th_20 fP_th_20
        (fun u => by unfold fZ_th_20; positivity)
        (fun u => by unfold fP_th_20; split_ifs <;> positivity) 47
      have h1R : (1 : ℝ) ≤ (chernoffS fZ_th_20 fP_th_20 47 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul := mul_le_mul_of_nonneg_right exp_20_le hSnn
    have hrat : ((485165196 : Rat) : ℝ) * (chernoffS fZ_th_20 fP_th_20 47 : ℝ) ≤ ((200199258926855742738179237017059420927903833913006953124337244377 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_th_20_47_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat

/-! ## Section 3: All 15 Wave-7 Progressive Gauss–Seidel World-Record Certificates (`dim-64..1024`) -/

def cfg_w7_dim1024_b46_t1608_194 : BkzConfig := ⟨1024, 46, 1802, 1608⟩
def cycleBound_w7_dim1024_b46_t1608_194 : Nat :=
  111949904550596949139176966763791484231255422042658817274924652335432944712309
def spaceBound_w7_dim1024_b46_t1608_194 : Nat := 2387347397248

private theorem postInsert_w7_dim1024_b46_t1608_194 :
    postInsertBoundCheck99 1024 1024 46 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim1024_b46_t1608_194 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_w7_dim1024_b46_t1608_194)
      cycleBound_w7_dim1024_b46_t1608_194 spaceBound_w7_dim1024_b46_t1608_194 3623132652 1 :=
  mkTargetCertProg chernoffSpec_theta_45 chernoffSpec_theta_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim1024_b46_t1608_194 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_w7_dim1024_b46_t1608_194 spaceBound_w7_dim1024_b46_t1608_194 3623132652 1
      (by decide) (by decide) (by unfold cfg_w7_dim1024_b46_t1608_194 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45 chernoffSpec_theta_46; decide)
    muBeta_46_le_45
    target_w7_dim1024
    postInsert_w7_dim1024_b46_t1608_194

def cfg_w7_dim896_b46_t1236_378 : BkzConfig := ⟨896, 46, 1614, 1236⟩
def cycleBound_w7_dim896_b46_t1236_378 : Nat :=
  112050372615554819058091361184830114419043990736851116934373820091495467716677
def spaceBound_w7_dim896_b46_t1236_378 : Nat := 2385992613248

private theorem postInsert_w7_dim896_b46_t1236_378 :
    postInsertBoundCheck99 896 896 46 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 896 = 240 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim896_b46_t1236_378 :
    RiscvPrefixCertificate 896 (bkzImage cfg_w7_dim896_b46_t1236_378)
      cycleBound_w7_dim896_b46_t1236_378 spaceBound_w7_dim896_b46_t1236_378 219681072 1 :=
  mkTargetCertProg chernoffSpec_theta_45 chernoffSpec_theta_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim896_b46_t1236_378 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 896 cfg_w7_dim896_b46_t1236_378 spaceBound_w7_dim896_b46_t1236_378 219681072 1
      (by decide) (by decide) (by unfold cfg_w7_dim896_b46_t1236_378 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45 chernoffSpec_theta_46; decide)
    muBeta_46_le_45
    target_w7_dim896
    postInsert_w7_dim896_b46_t1236_378

def cfg_w7_dim768_b46_t912_802 : BkzConfig := ⟨768, 46, 1714, 912⟩
def cycleBound_w7_dim768_b46_t912_802 : Nat :=
  112181706534386950468772055327356824181114484829423583004484084363714323253025
def spaceBound_w7_dim768_b46_t912_802 : Nat := 2384709080448

private theorem postInsert_w7_dim768_b46_t912_802 :
    postInsertBoundCheck99 768 768 46 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 768 = 208 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim768_b46_t912_802 :
    RiscvPrefixCertificate 768 (bkzImage cfg_w7_dim768_b46_t912_802)
      cycleBound_w7_dim768_b46_t912_802 spaceBound_w7_dim768_b46_t912_802 14048242 1 :=
  mkTargetCertProg chernoffSpec_theta_45 chernoffSpec_theta_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim768_b46_t912_802 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 768 cfg_w7_dim768_b46_t912_802 spaceBound_w7_dim768_b46_t912_802 14048242 1
      (by decide) (by decide) (by unfold cfg_w7_dim768_b46_t912_802 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45 chernoffSpec_theta_46; decide)
    muBeta_46_le_45
    target_w7_dim768
    postInsert_w7_dim768_b46_t912_802

def cfg_w7_dim640_b47_t612_2 : BkzConfig := ⟨640, 47, 614, 612⟩
def cycleBound_w7_dim640_b47_t612_2 : Nat :=
  90627028349940158762043038949826663628199645748634807159008296470407905317211
def spaceBound_w7_dim640_b47_t612_2 : Nat := 2383676228096

private theorem postInsert_w7_dim640_b47_t612_2 :
    postInsertBoundCheck99 640 640 47 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 640 = 176 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim640_b47_t612_2 :
    RiscvPrefixCertificate 640 (bkzImage cfg_w7_dim640_b47_t612_2)
      cycleBound_w7_dim640_b47_t612_2 spaceBound_w7_dim640_b47_t612_2 897677 1 :=
  mkTargetCertProg chernoffSpec_theta_46 chernoffSpec_theta_47
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim640_b47_t612_2 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 640 cfg_w7_dim640_b47_t612_2 spaceBound_w7_dim640_b47_t612_2 897677 1
      (by decide) (by decide) (by unfold cfg_w7_dim640_b47_t612_2 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46 chernoffSpec_theta_47; decide)
    muBeta_47_le_46
    target_w7_dim640
    postInsert_w7_dim640_b47_t612_2

def cfg_w7_dim512_b47_t396_12 : BkzConfig := ⟨512, 47, 408, 396⟩
def cycleBound_w7_dim512_b47_t396_12 : Nat :=
  109760122621387523069074700905468661157872195621619533839021625330844262666763
def spaceBound_w7_dim512_b47_t396_12 : Nat := 2382365808640

private theorem postInsert_w7_dim512_b47_t396_12 :
    postInsertBoundCheck99 512 512 47 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 512 = 144 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim512_b47_t396_12 :
    RiscvPrefixCertificate 512 (bkzImage cfg_w7_dim512_b47_t396_12)
      cycleBound_w7_dim512_b47_t396_12 spaceBound_w7_dim512_b47_t396_12 55647 1 :=
  mkTargetCertProg chernoffSpec_theta_46 chernoffSpec_theta_47
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim512_b47_t396_12 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 512 cfg_w7_dim512_b47_t396_12 spaceBound_w7_dim512_b47_t396_12 55647 1
      (by decide) (by decide) (by unfold cfg_w7_dim512_b47_t396_12 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46 chernoffSpec_theta_47; decide)
    muBeta_47_le_46
    target_w7_dim512
    postInsert_w7_dim512_b47_t396_12

def cfg_w7_dim400_b47_t252_42 : BkzConfig := ⟨400, 47, 294, 252⟩
def cycleBound_w7_dim400_b47_t252_42 : Nat :=
  110629442400305767241753002500503461261513714495787844741556507571379766184099
def spaceBound_w7_dim400_b47_t252_42 : Nat := 2381214148416

private theorem postInsert_w7_dim400_b47_t252_42 :
    postInsertBoundCheck99 400 400 47 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 400 = 116 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim400_b47_t252_42 :
    RiscvPrefixCertificate 400 (bkzImage cfg_w7_dim400_b47_t252_42)
      cycleBound_w7_dim400_b47_t252_42 spaceBound_w7_dim400_b47_t252_42 4794 1 :=
  mkTargetCertProg chernoffSpec_theta_46 chernoffSpec_theta_47
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim400_b47_t252_42 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 400 cfg_w7_dim400_b47_t252_42 spaceBound_w7_dim400_b47_t252_42 4794 1
      (by decide) (by decide) (by unfold cfg_w7_dim400_b47_t252_42 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46 chernoffSpec_theta_47; decide)
    muBeta_47_le_46
    target_w7_dim400
    postInsert_w7_dim400_b47_t252_42

def cfg_w7_dim320_b47_t168_122 : BkzConfig := ⟨320, 47, 290, 168⟩
def cycleBound_w7_dim320_b47_t168_122 : Nat :=
  112231369371649199887235655716290761498131516549024035761133839517625488672123
def spaceBound_w7_dim320_b47_t168_122 : Nat := 2380405463296

private theorem postInsert_w7_dim320_b47_t168_122 :
    postInsertBoundCheck99 320 320 47 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 320 = 96 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim320_b47_t168_122 :
    RiscvPrefixCertificate 320 (bkzImage cfg_w7_dim320_b47_t168_122)
      cycleBound_w7_dim320_b47_t168_122 spaceBound_w7_dim320_b47_t168_122 873 1 :=
  mkTargetCertProg chernoffSpec_theta_46 chernoffSpec_theta_47
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim320_b47_t168_122 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 320 cfg_w7_dim320_b47_t168_122 spaceBound_w7_dim320_b47_t168_122 873 1
      (by decide) (by decide) (by unfold cfg_w7_dim320_b47_t168_122 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46 chernoffSpec_theta_47; decide)
    muBeta_47_le_46
    target_w7_dim320
    postInsert_w7_dim320_b47_t168_122

def cfg_w7_dim256_b47_t0_108 : BkzConfig := ⟨256, 47, 108, 0⟩
def cycleBound_w7_dim256_b47_t0_108 : Nat :=
  35554788448786138296444564866295118880208685723307040111130068970388590718603
def spaceBound_w7_dim256_b47_t0_108 : Nat := 2379759715328

private theorem postInsert_w7_dim256_b47_t0_108 :
    postInsertBoundCheck99 256 256 47 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 256 = 80 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim256_b47_t0_108 :
    RiscvPrefixCertificate 256 (bkzImage cfg_w7_dim256_b47_t0_108)
      cycleBound_w7_dim256_b47_t0_108 spaceBound_w7_dim256_b47_t0_108 2262 10 :=
  mkTargetCertProg chernoffSpec_theta_46 chernoffSpec_theta_47
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim256_b47_t0_108 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 256 cfg_w7_dim256_b47_t0_108 spaceBound_w7_dim256_b47_t0_108 2262 10
      (by decide) (by decide) (by unfold cfg_w7_dim256_b47_t0_108 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46 chernoffSpec_theta_47; decide)
    muBeta_47_le_46
    target_w7_dim256
    postInsert_w7_dim256_b47_t0_108

def cfg_w7_dim224_b48_t84_1 : BkzConfig := ⟨224, 48, 85, 84⟩
def cycleBound_w7_dim224_b48_t84_1 : Nat :=
  107971241857218709387204635410726969395557277920281089871935807235875419396042
def spaceBound_w7_dim224_b48_t84_1 : Nat := 2379534996864

private theorem postInsert_w7_dim224_b48_t84_1 :
    postInsertBoundCheck99 224 224 48 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 224 = 72 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim224_b48_t84_1 :
    RiscvPrefixCertificate 224 (bkzImage cfg_w7_dim224_b48_t84_1)
      cycleBound_w7_dim224_b48_t84_1 spaceBound_w7_dim224_b48_t84_1 11433 100 :=
  mkTargetCertProg chernoffSpec_theta_47 chernoffSpec_theta_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim224_b48_t84_1 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 224 cfg_w7_dim224_b48_t84_1 spaceBound_w7_dim224_b48_t84_1 11433 100
      (by decide) (by decide) (by unfold cfg_w7_dim224_b48_t84_1 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_47 chernoffSpec_theta_48; decide)
    muBeta_48_le_47
    target_w7_dim224
    postInsert_w7_dim224_b48_t84_1

def cfg_w7_dim208_b48_t84_1 : BkzConfig := ⟨208, 48, 85, 84⟩
def cycleBound_w7_dim208_b48_t84_1 : Nat :=
  77774290035526711399805459121073568615534864447753877675227088947819854256188
def spaceBound_w7_dim208_b48_t84_1 : Nat := 2379367073536

private theorem postInsert_w7_dim208_b48_t84_1 :
    postInsertBoundCheck99 208 208 48 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 208 = 68 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim208_b48_t84_1 :
    RiscvPrefixCertificate 208 (bkzImage cfg_w7_dim208_b48_t84_1)
      cycleBound_w7_dim208_b48_t84_1 spaceBound_w7_dim208_b48_t84_1 8158 100 :=
  mkTargetCertProg chernoffSpec_theta_47 chernoffSpec_theta_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim208_b48_t84_1 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 208 cfg_w7_dim208_b48_t84_1 spaceBound_w7_dim208_b48_t84_1 8158 100
      (by decide) (by decide) (by unfold cfg_w7_dim208_b48_t84_1 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_47 chernoffSpec_theta_48; decide)
    muBeta_48_le_47
    target_w7_dim208
    postInsert_w7_dim208_b48_t84_1

def cfg_w7_dim192_b48_t72_2 : BkzConfig := ⟨192, 48, 74, 72⟩
def cycleBound_w7_dim192_b48_t72_2 : Nat :=
  95419119574461130689922178333583974059436855168479002501357218526164576209817
def spaceBound_w7_dim192_b48_t72_2 : Nat := 2379199215744

private theorem postInsert_w7_dim192_b48_t72_2 :
    postInsertBoundCheck99 192 192 48 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 192 = 64 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim192_b48_t72_2 :
    RiscvPrefixCertificate 192 (bkzImage cfg_w7_dim192_b48_t72_2)
      cycleBound_w7_dim192_b48_t72_2 spaceBound_w7_dim192_b48_t72_2 5790 100 :=
  mkTargetCertProg chernoffSpec_theta_47 chernoffSpec_theta_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim192_b48_t72_2 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 192 cfg_w7_dim192_b48_t72_2 spaceBound_w7_dim192_b48_t72_2 5790 100
      (by decide) (by decide) (by unfold cfg_w7_dim192_b48_t72_2 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_47 chernoffSpec_theta_48; decide)
    muBeta_48_le_47
    target_w7_dim192
    postInsert_w7_dim192_b48_t72_2

def cfg_w7_dim160_b48_t48_5 : BkzConfig := ⟨160, 48, 53, 48⟩
def cycleBound_w7_dim160_b48_t48_5 : Nat :=
  97730609740571283497581299139588251254471091943496949598201417958024500316718
def spaceBound_w7_dim160_b48_t48_5 : Nat := 2378862058368

private theorem postInsert_w7_dim160_b48_t48_5 :
    postInsertBoundCheck99 160 160 48 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 160 = 56 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim160_b48_t48_5 :
    RiscvPrefixCertificate 160 (bkzImage cfg_w7_dim160_b48_t48_5)
      cycleBound_w7_dim160_b48_t48_5 spaceBound_w7_dim160_b48_t48_5 2909 100 :=
  mkTargetCertProg chernoffSpec_theta_47 chernoffSpec_theta_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim160_b48_t48_5 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 160 cfg_w7_dim160_b48_t48_5 spaceBound_w7_dim160_b48_t48_5 2909 100
      (by decide) (by decide) (by unfold cfg_w7_dim160_b48_t48_5 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_47 chernoffSpec_theta_48; decide)
    muBeta_48_le_47
    target_w7_dim160
    postInsert_w7_dim160_b48_t48_5

def cfg_w7_dim128_b48_t36_15 : BkzConfig := ⟨128, 48, 51, 36⟩
def cycleBound_w7_dim128_b48_t36_15 : Nat :=
  106905062360110146712429501518342340996732565876087989997284183820490017175386
def spaceBound_w7_dim128_b48_t36_15 : Nat := 2378527383168

private theorem postInsert_w7_dim128_b48_t36_15 :
    postInsertBoundCheck99 128 128 48 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 128 = 48 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim128_b48_t36_15 :
    RiscvPrefixCertificate 128 (bkzImage cfg_w7_dim128_b48_t36_15)
      cycleBound_w7_dim128_b48_t36_15 spaceBound_w7_dim128_b48_t36_15 1489 100 :=
  mkTargetCertProg chernoffSpec_theta_47 chernoffSpec_theta_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim128_b48_t36_15 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 128 cfg_w7_dim128_b48_t36_15 spaceBound_w7_dim128_b48_t36_15 1489 100
      (by decide) (by decide) (by unfold cfg_w7_dim128_b48_t36_15 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_47 chernoffSpec_theta_48; decide)
    muBeta_48_le_47
    target_w7_dim128
    postInsert_w7_dim128_b48_t36_15

def cfg_w7_dim96_b48_t36_36 : BkzConfig := ⟨96, 48, 72, 36⟩
def cycleBound_w7_dim96_b48_t36_36 : Nat :=
  69794372864481160271791735165122201913227778665915395689588004181187567680155
def spaceBound_w7_dim96_b48_t36_36 : Nat := 2378192849280

private theorem postInsert_w7_dim96_b48_t36_36 :
    postInsertBoundCheck99 96 96 48 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 96 = 40 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim96_b48_t36_36 :
    RiscvPrefixCertificate 96 (bkzImage cfg_w7_dim96_b48_t36_36)
      cycleBound_w7_dim96_b48_t36_36 spaceBound_w7_dim96_b48_t36_36 774 100 :=
  mkTargetCertProg chernoffSpec_theta_47 chernoffSpec_theta_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim96_b48_t36_36 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 96 cfg_w7_dim96_b48_t36_36 spaceBound_w7_dim96_b48_t36_36 774 100
      (by decide) (by decide) (by unfold cfg_w7_dim96_b48_t36_36 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_47 chernoffSpec_theta_48; decide)
    muBeta_48_le_47
    target_w7_dim96
    postInsert_w7_dim96_b48_t36_36

def cfg_w7_dim64_b48_t0_24 : BkzConfig := ⟨64, 48, 24, 0⟩
def cycleBound_w7_dim64_b48_t0_24 : Nat :=
  6223464772090382123887139620724451535039207606342526051037361775676857351891
def spaceBound_w7_dim64_b48_t0_24 : Nat := 2377858446464

private theorem postInsert_w7_dim64_b48_t0_24 :
    postInsertBoundCheck99 64 64 48 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 64 = 32 := by decide
  rw [hbits]
  norm_num

theorem cert_w7_dim64_b48_t0_24 :
    RiscvPrefixCertificate 64 (bkzImage cfg_w7_dim64_b48_t0_24)
      cycleBound_w7_dim64_b48_t0_24 spaceBound_w7_dim64_b48_t0_24 409 100 :=
  mkTargetCertProg chernoffSpec_theta_47 chernoffSpec_theta_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w7_dim64_b48_t0_24 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_w7_dim64_b48_t0_24 spaceBound_w7_dim64_b48_t0_24 409 100
      (by decide) (by decide) (by unfold cfg_w7_dim64_b48_t0_24 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_47 chernoffSpec_theta_48; decide)
    muBeta_48_le_47
    target_w7_dim64
    postInsert_w7_dim64_b48_t0_24

#print axioms cert_w7_dim1024_b46_t1608_194
#print axioms cert_w7_dim896_b46_t1236_378
#print axioms cert_w7_dim768_b46_t912_802
#print axioms cert_w7_dim640_b47_t612_2
#print axioms cert_w7_dim512_b47_t396_12
#print axioms cert_w7_dim400_b47_t252_42
#print axioms cert_w7_dim320_b47_t168_122
#print axioms cert_w7_dim256_b47_t0_108
#print axioms cert_w7_dim224_b48_t84_1
#print axioms cert_w7_dim208_b48_t84_1
#print axioms cert_w7_dim192_b48_t72_2
#print axioms cert_w7_dim160_b48_t48_5
#print axioms cert_w7_dim128_b48_t36_15
#print axioms cert_w7_dim96_b48_t36_36
#print axioms cert_w7_dim64_b48_t0_24

end HermiteSVP.Bkz.Targets
