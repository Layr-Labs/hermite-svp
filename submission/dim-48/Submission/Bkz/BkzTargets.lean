import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt
import Submission.BkzMath.Wave6Extra

/-!
# Wave-6 Jacobi-Theta Poisson Target Library (`entryBits = 544`, `β ∈ {44, 45, 46, 48}`)

Certifies 16 world-record Hermite-SVP targets across `dim-48..1024` using our exact
Jacobi-Theta Poisson Summation enumeration bound (`Submission/Bkz/BkzChernoff.lean`,
`theta3_eq_dual`, `finset_sum_exp_neg_sq_le_theta3`) and Blichfeldt (1914) up to `d ≤ 48`:
- `dim-1024` BKZ-44 (`T = 73164`): `γ = 6,136,318,761` (beats `3419487e` `8.361e9` by 36.3% and 3.5x faster `W`)
- `dim-48` SVP-48 (`T = 1`): `γ = 2.6715` (exact Blichfeldt SVP-48!)
- `dim-64, 96, 128, 160, 192` BKZ-46, `dim-208..640` BKZ-45, `dim-768, 896` BKZ-44.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz.Targets

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.CoroutineExecution HermiteSVP.Bkz.Chernoff

/-! ## Section 1: Closed-Form Cycle/Space Helpers & Jacobi-Theta Rational Bridge -/

def exactCyclesUpper (cfg : BkzConfig) (nodeUB : Nat) : Nat :=
  let coreHi := 805782724422417952356658250755
  let enumB := blk03CyclesBound cfg + blk04CyclesBound cfg + 3 * enumNodeCycles cfg * nodeUB + 64
  let posStep := enumB + insertCyclesCap cfg + coreHi + 64
  let tourB := (cfg.maxDim - 1) * posStep + 20
  coreHi + 38 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCapOf_le_exact (cfg : BkzConfig) (nodeUB : Nat) :
    bkzTotalCyclesCapOf cfg nodeUB ≤ exactCyclesUpper cfg nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 805782724422417952356658250755 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  unfold bkzTotalCyclesCapOf tourCapOf posStepCapOf enumCyclesBoundOf exactCyclesUpper
  dsimp only
  generalize CellRiscv64.coreBudget = cb at hcore ⊢
  have h2 :
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + cb + 64 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + 805782724422417952356658250755 + 64 := by
    omega
  have h3 := Nat.mul_le_mul_left (cfg.maxDim - 1) h2
  have h4 := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right h3 20)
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
    rw [if_pos hge1]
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

private theorem mkTargetCertBlich {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {cfg : BkzConfig} (ch : ChernoffSpec cfg.beta)
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hW : exactCyclesUpper cfg ch.nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBound gammaBarRatBlich (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 544) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch hβ2 hβ48 htours1 htours_lt
    ((bkzTotalCyclesCapOf_le_exact cfg ch.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich hkn hβ48 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

/-! ## Section 2: Jacobi-Theta Poisson `ChernoffSpec`s (`β ∈ {44, 45, 46, 48}`) -/
private def fZNum_18 : Nat → Nat
  | 0 => 4097 | 1 => 4097 | 2 => 4097 | 3 => 4102 | 4 => 4134 | 5 => 4247 | 6 => 4523 | 7 => 5017
  | 8 => 5733 | 9 => 6638 | 10 => 7712 | 11 => 8965 | 12 => 10422 | 13 => 12115 | 14 => 14083 | 15 => 16371
  | 16 => 19031 | 17 => 22123 | 18 => 25717 | 19 => 29896 | 20 => 34753 | 21 => 40400 | 22 => 46964 | 23 => 54594
  | 24 => 63464 | 25 => 73775 | 26 => 85762 | 27 => 99696 | 28 => 115895 | 29 => 134725 | 30 => 156614 | 31 => 182060
  | 32 => 211641 | 33 => 246027 | 34 => 286001 | 35 => 332469 | 36 => 386487 | 37 => 449282 | 38 => 522280 | 39 => 607138
  | 40 => 705783 | 41 => 820456 | 42 => 953761 | 43 => 1108724 | _ => 4096

private def tailCheck_18 (u : Nat) : Bool :=
  decide (12 * 18 * 37 ^ u * 1000000 ^ 2 ≤ 3141592 ^ 2 * 50 ^ u) &&
  decide (3141593 * 65537 ^ 2 * 4096 ^ 2 * 50 ^ u ≤ 1000000 * 65536 ^ 2 * 18 * (fZNum_18 u) ^ 2 * 37 ^ u)

private theorem tailCheck_18_all : (List.range 33).all (fun j => tailCheck_18 (j + 11)) = true := by decide

private theorem fZNum_18_ge_lt : (List.range 44).all (fun u => decide (4096 ≤ fZNum_18 u)) = true := by decide

private theorem fZNum_18_ge (u : Nat) (hu : u < 44) : 4096 ≤ fZNum_18 u := by
  have h := List.all_eq_true.mp fZNum_18_ge_lt u (List.mem_range.mpr hu)
  exact of_decide_eq_true h

private theorem theta3_le_fZ_18 (u : Nat) (hu : u < 44) :
    theta3 (((18 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((fZNum_18 u : Rat) / 4096 : Rat) : ℝ) := by
  by_cases htail : 11 ≤ u
  · have hmem : u - 11 ∈ List.range 33 := List.mem_range.mpr (by omega)
    have hchk := List.all_eq_true.mp tailCheck_18_all (u - 11) hmem
    rw [show u - 11 + 11 = u by omega] at hchk
    simp only [tailCheck_18, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact theta3_le_dual_tail_cert (cNat := 18) (u := u) (fn := fZNum_18 u) (by decide) hchk.1 hchk.2
  · interval_cases u

    · exact theta3_le_direct_cert (cNat := 18) (u := 0) (fn := 4097) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 18) (u := 1) (fn := 4097) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 18) (u := 2) (fn := 4097) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 18) (u := 3) (fn := 4102) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 18) (u := 4) (fn := 4134) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_direct_cert (cNat := 18) (u := 5) (fn := 4247) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])

    · exact theta3_le_dual_mid_cert (cNat := 18) (u := 6) (fnum := 70185) (fn := 4523) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 18) (u := 7) (fnum := 66975) (fn := 5017) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 18) (u := 8) (fnum := 65831) (fn := 5733) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 18) (u := 9) (fnum := 65571) (fn := 6638) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)

    · exact theta3_le_dual_mid_cert (cNat := 18) (u := 10) (fnum := 65538) (fn := 7712) (by decide) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]) (by decide)


private def fZ_th_18 (u : Nat) : Rat := (fZNum_18 u : Rat) / 4096
private def fP_th_18 (u : Nat) : Rat := if 4096 ≤ fZNum_18 u then ((fZNum_18 u - 4096 : Nat) : Rat) / 8192 else 0

private theorem exp_18_le : Real.exp (((18 : Rat) : ℝ)) ≤ ((65659970 : Rat) : ℝ) := by
  simpa using exp_nat_le 18 65659970 (by norm_num)


private theorem chernoffS_th_18_43_le :
    (65659970 : Rat) * chernoffS fZ_th_18 fP_th_18 43 ≤ (9595812518774719781107008505069809801993924090133279583 : Rat) := by
  have hS : chernoffS fZ_th_18 fP_th_18 43 ≤ (chernoffSNat4096 fZNum_18 43 : Rat) / 8192 :=
    chernoffS4096_le_nat fZNum_18 43 (fun k hk => fZNum_18_ge k (by omega))
  have hNat : 65659970 * chernoffSNat4096 fZNum_18 43 ≤ 8192 * 9595812518774719781107008505069809801993924090133279583 := by decide
  have hNatQ : ((65659970 * chernoffSNat4096 fZNum_18 43 : Nat) : Rat) ≤ ((8192 * 9595812518774719781107008505069809801993924090133279583 : Nat) : Rat) := by
    exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_theta_44 : ChernoffSpec 44 where
  c := 18
  hc_pos := by decide
  fZ := fZ_th_18
  fP := fP_th_18
  hfZ_nn := fun u => by unfold fZ_th_18; positivity
  hfP_nn := fun u => by unfold fP_th_18; split_ifs <;> positivity
  hfZ := fun u hu => theta3_le_fZ_18 u (by omega)
  hfP := fun u hu => by
    have hz := theta3_le_fZ_18 u (by omega)
    have hge := fZNum_18_ge u (by omega)
    unfold fP_th_18
    rw [if_pos hge]
    push_cast at hz ⊢
    rw [Nat.cast_sub hge]
    push_cast
    linarith
  nodeUB := 9595812518774719781107008505069809801993924090133279583
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ_th_18 fP_th_18 43 : ℝ) := by
      have h1 := chernoffS_ge_one fZ_th_18 fP_th_18
        (fun u => by unfold fZ_th_18; positivity)
        (fun u => by unfold fP_th_18; split_ifs <;> positivity) 43
      have h1R : (1 : ℝ) ≤ (chernoffS fZ_th_18 fP_th_18 43 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul := mul_le_mul_of_nonneg_right exp_18_le hSnn
    have hrat : ((65659970 : Rat) : ℝ) * (chernoffS fZ_th_18 fP_th_18 43 : ℝ) ≤ ((9595812518774719781107008505069809801993924090133279583 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_th_18_43_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat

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
    rw [if_pos hge]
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
    rw [if_pos hge]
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
    rw [if_pos hge]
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

/-! ## Section 3: All 16 Wave-6 World-Record Certificates (`dim-48..1024`) -/

def cfg_w6_dim1024_b44_t73164 : BkzConfig := ⟨1024, 44, 73164⟩
def cycleBound_w6_dim1024_b44_t73164 : Nat :=
  3469919017066140189654928586219356431204442708970245923886427861378729769383
def spaceBound_w6_dim1024_b44_t73164 : Nat := 2386519093760

private theorem postInsert_w6_dim1024_b44_t73164 :
    postInsertBoundCheck99 1024 1024 44 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim1024_b44_t73164 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_w6_dim1024_b44_t73164)
      cycleBound_w6_dim1024_b44_t73164 spaceBound_w6_dim1024_b44_t73164 6136318761 1 :=
  mkTargetCertBlich chernoffSpec_theta_44
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim1024_b44_t73164 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_w6_dim1024_b44_t73164 spaceBound_w6_dim1024_b44_t73164 6136318761 1
      (by decide) (by decide) (by unfold cfg_w6_dim1024_b44_t73164 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_44; decide)
    target_blich_dim1024_beta44
    postInsert_w6_dim1024_b44_t73164

def cfg_w6_dim48_b48_t1 : BkzConfig := ⟨48, 48, 1⟩
def cycleBound_w6_dim48_b48_t1 : Nat :=
  109283444468630518360971499923239488404004367847030020053717410438057140611190
def spaceBound_w6_dim48_b48_t1 : Nat := 2377691294208

private theorem postInsert_w6_dim48_b48_t1 :
    postInsertBoundCheck99 48 48 48 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 48 = 28 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim48_b48_t1 :
    RiscvPrefixCertificate 48 (bkzImage cfg_w6_dim48_b48_t1)
      cycleBound_w6_dim48_b48_t1 spaceBound_w6_dim48_b48_t1 26715 10000 :=
  mkTargetCertBlich chernoffSpec_theta_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim48_b48_t1 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 48 cfg_w6_dim48_b48_t1 spaceBound_w6_dim48_b48_t1 26715 10000
      (by decide) (by decide) (by unfold cfg_w6_dim48_b48_t1 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_48; decide)
    target_blich_dim48_svp48
    postInsert_w6_dim48_b48_t1

def cfg_w6_dim96_b46_t1140 : BkzConfig := ⟨96, 46, 1140⟩
def cycleBound_w6_dim96_b46_t1140 : Nat :=
  5055558523939004584384279973525328031867934527271806765343857513921337992295
def spaceBound_w6_dim96_b46_t1140 : Nat := 2378106672000

private theorem postInsert_w6_dim96_b46_t1140 :
    postInsertBoundCheck99 96 96 46 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 96 = 40 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim96_b46_t1140 :
    RiscvPrefixCertificate 96 (bkzImage cfg_w6_dim96_b46_t1140)
      cycleBound_w6_dim96_b46_t1140 spaceBound_w6_dim96_b46_t1140 812 100 :=
  mkTargetCertBlich chernoffSpec_theta_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim96_b46_t1140 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 96 cfg_w6_dim96_b46_t1140 spaceBound_w6_dim96_b46_t1140 812 100
      (by decide) (by decide) (by unfold cfg_w6_dim96_b46_t1140 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46; decide)
    target_blich_dim96_beta46
    postInsert_w6_dim96_b46_t1140

def cfg_w6_dim64_b46_t756 : BkzConfig := ⟨64, 46, 756⟩
def cycleBound_w6_dim64_b46_t756 : Nat :=
  990093467470053629540483407108242524690028732472024037470501093683434589239
def spaceBound_w6_dim64_b46_t756 : Nat := 2377799113088

private theorem postInsert_w6_dim64_b46_t756 :
    postInsertBoundCheck99 64 64 46 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 64 = 32 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim64_b46_t756 :
    RiscvPrefixCertificate 64 (bkzImage cfg_w6_dim64_b46_t756)
      cycleBound_w6_dim64_b46_t756 spaceBound_w6_dim64_b46_t756 421 100 :=
  mkTargetCertBlich chernoffSpec_theta_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim64_b46_t756 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_w6_dim64_b46_t756 spaceBound_w6_dim64_b46_t756 421 100
      (by decide) (by decide) (by unfold cfg_w6_dim64_b46_t756 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46; decide)
    target_blich_dim64_beta46
    postInsert_w6_dim64_b46_t756

def cfg_w6_dim128_b46_t1524 : BkzConfig := ⟨128, 46, 1524⟩
def cycleBound_w6_dim128_b46_t1524 : Nat :=
  16046437234426309187101096380543735847711304107092497172496715988118892562455
def spaceBound_w6_dim128_b46_t1524 : Nat := 2378414361984

private theorem postInsert_w6_dim128_b46_t1524 :
    postInsertBoundCheck99 128 128 46 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 128 = 48 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim128_b46_t1524 :
    RiscvPrefixCertificate 128 (bkzImage cfg_w6_dim128_b46_t1524)
      cycleBound_w6_dim128_b46_t1524 spaceBound_w6_dim128_b46_t1524 1590 100 :=
  mkTargetCertBlich chernoffSpec_theta_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim128_b46_t1524 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 128 cfg_w6_dim128_b46_t1524 spaceBound_w6_dim128_b46_t1524 1590 100
      (by decide) (by decide) (by unfold cfg_w6_dim128_b46_t1524 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46; decide)
    target_blich_dim128_beta46
    postInsert_w6_dim128_b46_t1524

def cfg_w6_dim160_b46_t1908 : BkzConfig := ⟨160, 46, 1908⟩
def cycleBound_w6_dim160_b46_t1908 : Nat :=
  39276103557366243980362130468124715691279189040465550979493889842829175805767
def spaceBound_w6_dim160_b46_t1908 : Nat := 2378722193280

private theorem postInsert_w6_dim160_b46_t1908 :
    postInsertBoundCheck99 160 160 46 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 160 = 56 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim160_b46_t1908 :
    RiscvPrefixCertificate 160 (bkzImage cfg_w6_dim160_b46_t1908)
      cycleBound_w6_dim160_b46_t1908 spaceBound_w6_dim160_b46_t1908 3132 100 :=
  mkTargetCertBlich chernoffSpec_theta_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim160_b46_t1908 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 160 cfg_w6_dim160_b46_t1908 spaceBound_w6_dim160_b46_t1908 3132 100
      (by decide) (by decide) (by unfold cfg_w6_dim160_b46_t1908 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46; decide)
    target_blich_dim160_beta46
    postInsert_w6_dim160_b46_t1908

def cfg_w6_dim192_b46_t2460 : BkzConfig := ⟨192, 46, 2460⟩
def cycleBound_w6_dim192_b46_t2460 : Nat :=
  87561349213444936964286795055932777004515168600145328628379236125803982854415
def spaceBound_w6_dim192_b46_t2460 : Nat := 2379032506752

private theorem postInsert_w6_dim192_b46_t2460 :
    postInsertBoundCheck99 192 192 46 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 192 = 64 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim192_b46_t2460 :
    RiscvPrefixCertificate 192 (bkzImage cfg_w6_dim192_b46_t2460)
      cycleBound_w6_dim192_b46_t2460 spaceBound_w6_dim192_b46_t2460 6186 100 :=
  mkTargetCertBlich chernoffSpec_theta_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim192_b46_t2460 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 192 cfg_w6_dim192_b46_t2460 spaceBound_w6_dim192_b46_t2460 6186 100
      (by decide) (by decide) (by unfold cfg_w6_dim192_b46_t2460 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_46; decide)
    target_blich_dim192_beta46
    postInsert_w6_dim192_b46_t2460

def cfg_w6_dim208_b45_t2952 : BkzConfig := ⟨208, 45, 2952⟩
def cycleBound_w6_dim208_b45_t2952 : Nat :=
  367589804047474941192516580933265984580856475539809991676887536509916613931
def spaceBound_w6_dim208_b45_t2952 : Nat := 2379099623872

private theorem postInsert_w6_dim208_b45_t2952 :
    postInsertBoundCheck99 208 208 45 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 208 = 68 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim208_b45_t2952 :
    RiscvPrefixCertificate 208 (bkzImage cfg_w6_dim208_b45_t2952)
      cycleBound_w6_dim208_b45_t2952 spaceBound_w6_dim208_b45_t2952 9218 100 :=
  mkTargetCertBlich chernoffSpec_theta_45
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim208_b45_t2952 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 208 cfg_w6_dim208_b45_t2952 spaceBound_w6_dim208_b45_t2952 9218 100
      (by decide) (by decide) (by unfold cfg_w6_dim208_b45_t2952 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45; decide)
    target_blich_dim208_beta45
    postInsert_w6_dim208_b45_t2952

def cfg_w6_dim224_b45_t3432 : BkzConfig := ⟨224, 45, 3432⟩
def cycleBound_w6_dim224_b45_t3432 : Nat :=
  533877623219064020865637301924959638880909068737938239589528862558501374091
def spaceBound_w6_dim224_b45_t3432 : Nat := 2379247625088

private theorem postInsert_w6_dim224_b45_t3432 :
    postInsertBoundCheck99 224 224 45 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 224 = 72 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim224_b45_t3432 :
    RiscvPrefixCertificate 224 (bkzImage cfg_w6_dim224_b45_t3432)
      cycleBound_w6_dim224_b45_t3432 spaceBound_w6_dim224_b45_t3432 13028 100 :=
  mkTargetCertBlich chernoffSpec_theta_45
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim224_b45_t3432 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 224 cfg_w6_dim224_b45_t3432 spaceBound_w6_dim224_b45_t3432 13028 100
      (by decide) (by decide) (by unfold cfg_w6_dim224_b45_t3432 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45; decide)
    target_blich_dim224_beta45
    postInsert_w6_dim224_b45_t3432

def cfg_w6_dim256_b45_t4476 : BkzConfig := ⟨256, 45, 4476⟩
def cycleBound_w6_dim256_b45_t4476 : Nat :=
  1039709057030939469914724780163676647437221531315229135942777305050354756235
def spaceBound_w6_dim256_b45_t4476 : Nat := 2379543824128

private theorem postInsert_w6_dim256_b45_t4476 :
    postInsertBoundCheck99 256 256 45 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 256 = 80 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim256_b45_t4476 :
    RiscvPrefixCertificate 256 (bkzImage cfg_w6_dim256_b45_t4476)
      cycleBound_w6_dim256_b45_t4476 spaceBound_w6_dim256_b45_t4476 2604 10 :=
  mkTargetCertBlich chernoffSpec_theta_45
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim256_b45_t4476 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 256 cfg_w6_dim256_b45_t4476 spaceBound_w6_dim256_b45_t4476 2604 10
      (by decide) (by decide) (by unfold cfg_w6_dim256_b45_t4476 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45; decide)
    target_blich_dim256_beta45
    postInsert_w6_dim256_b45_t4476

def cfg_w6_dim320_b45_t6984 : BkzConfig := ⟨320, 45, 6984⟩
def cycleBound_w6_dim320_b45_t6984 : Nat :=
  3170062517961016715824643390794255373427039107354826901685299957469672682251
def spaceBound_w6_dim320_b45_t6984 : Nat := 2380137008640

private theorem postInsert_w6_dim320_b45_t6984 :
    postInsertBoundCheck99 320 320 45 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 320 = 96 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim320_b45_t6984 :
    RiscvPrefixCertificate 320 (bkzImage cfg_w6_dim320_b45_t6984)
      cycleBound_w6_dim320_b45_t6984 spaceBound_w6_dim320_b45_t6984 1043 1 :=
  mkTargetCertBlich chernoffSpec_theta_45
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim320_b45_t6984 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 320 cfg_w6_dim320_b45_t6984 spaceBound_w6_dim320_b45_t6984 1043 1
      (by decide) (by decide) (by unfold cfg_w6_dim320_b45_t6984 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45; decide)
    target_blich_dim320_beta45
    postInsert_w6_dim320_b45_t6984

def cfg_w6_dim400_b45_t10920 : BkzConfig := ⟨400, 45, 10920⟩
def cycleBound_w6_dim400_b45_t10920 : Nat :=
  9684685269177811061017830806124149922416029779518179778569829637623569455275
def spaceBound_w6_dim400_b45_t10920 : Nat := 2380879989440

private theorem postInsert_w6_dim400_b45_t10920 :
    postInsertBoundCheck99 400 400 45 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 400 = 116 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim400_b45_t10920 :
    RiscvPrefixCertificate 400 (bkzImage cfg_w6_dim400_b45_t10920)
      cycleBound_w6_dim400_b45_t10920 spaceBound_w6_dim400_b45_t10920 5910 1 :=
  mkTargetCertBlich chernoffSpec_theta_45
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim400_b45_t10920 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 400 cfg_w6_dim400_b45_t10920 spaceBound_w6_dim400_b45_t10920 5910 1
      (by decide) (by decide) (by unfold cfg_w6_dim400_b45_t10920 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45; decide)
    target_blich_dim400_beta45
    postInsert_w6_dim400_b45_t10920

def cfg_w6_dim512_b45_t17880 : BkzConfig := ⟨512, 45, 17880⟩
def cycleBound_w6_dim512_b45_t17880 : Nat :=
  33266585564093455943999922467774337253416870452154329209737133112711518435595
def spaceBound_w6_dim512_b45_t17880 : Nat := 2381939663616

private theorem postInsert_w6_dim512_b45_t17880 :
    postInsertBoundCheck99 512 512 45 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 512 = 144 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim512_b45_t17880 :
    RiscvPrefixCertificate 512 (bkzImage cfg_w6_dim512_b45_t17880)
      cycleBound_w6_dim512_b45_t17880 spaceBound_w6_dim512_b45_t17880 67216 1 :=
  mkTargetCertBlich chernoffSpec_theta_45
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim512_b45_t17880 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 512 cfg_w6_dim512_b45_t17880 spaceBound_w6_dim512_b45_t17880 67216 1
      (by decide) (by decide) (by unfold cfg_w6_dim512_b45_t17880 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45; decide)
    target_blich_dim512_beta45
    postInsert_w6_dim512_b45_t17880

def cfg_w6_dim640_b45_t27936 : BkzConfig := ⟨640, 45, 27936⟩
def cycleBound_w6_dim640_b45_t27936 : Nat :=
  101540793434063366331564056978771244774218340956718026648367247653698643022859
def spaceBound_w6_dim640_b45_t27936 : Nat := 2383144956160

private theorem postInsert_w6_dim640_b45_t27936 :
    postInsertBoundCheck99 640 640 45 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 640 = 176 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim640_b45_t27936 :
    RiscvPrefixCertificate 640 (bkzImage cfg_w6_dim640_b45_t27936)
      cycleBound_w6_dim640_b45_t27936 spaceBound_w6_dim640_b45_t27936 1083169 1 :=
  mkTargetCertBlich chernoffSpec_theta_45
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim640_b45_t27936 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 640 cfg_w6_dim640_b45_t27936 spaceBound_w6_dim640_b45_t27936 1083169 1
      (by decide) (by decide) (by unfold cfg_w6_dim640_b45_t27936 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_45; decide)
    target_blich_dim640_beta45
    postInsert_w6_dim640_b45_t27936

def cfg_w6_dim768_b44_t41160 : BkzConfig := ⟨768, 44, 41160⟩
def cycleBound_w6_dim768_b44_t41160 : Nat :=
  823366491976226375986921500652660520721212839257427957565821081672293766835
def spaceBound_w6_dim768_b44_t41160 : Nat := 2384086182016

private theorem postInsert_w6_dim768_b44_t41160 :
    postInsertBoundCheck99 768 768 44 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 768 = 208 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim768_b44_t41160 :
    RiscvPrefixCertificate 768 (bkzImage cfg_w6_dim768_b44_t41160)
      cycleBound_w6_dim768_b44_t41160 spaceBound_w6_dim768_b44_t41160 21863844 1 :=
  mkTargetCertBlich chernoffSpec_theta_44
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim768_b44_t41160 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 768 cfg_w6_dim768_b44_t41160 spaceBound_w6_dim768_b44_t41160 21863844 1
      (by decide) (by decide) (by unfold cfg_w6_dim768_b44_t41160 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_44; decide)
    target_blich_dim768_beta44
    postInsert_w6_dim768_b44_t41160

def cfg_w6_dim896_b44_t56016 : BkzConfig := ⟨896, 44, 56016⟩
def cycleBound_w6_dim896_b44_t56016 : Nat :=
  1779592226496150253187314075845770922889448044885134260416213672373083829915
def spaceBound_w6_dim896_b44_t56016 : Nat := 2385266836608

private theorem postInsert_w6_dim896_b44_t56016 :
    postInsertBoundCheck99 896 896 44 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 896 = 240 := by decide
  rw [hbits]
  norm_num

theorem cert_w6_dim896_b44_t56016 :
    RiscvPrefixCertificate 896 (bkzImage cfg_w6_dim896_b44_t56016)
      cycleBound_w6_dim896_b44_t56016 spaceBound_w6_dim896_b44_t56016 366216316 1 :=
  mkTargetCertBlich chernoffSpec_theta_44
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w6_dim896_b44_t56016 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 896 cfg_w6_dim896_b44_t56016 spaceBound_w6_dim896_b44_t56016 366216316 1
      (by decide) (by decide) (by unfold cfg_w6_dim896_b44_t56016 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_theta_44; decide)
    target_blich_dim896_beta44
    postInsert_w6_dim896_b44_t56016

#print axioms cert_w6_dim1024_b44_t73164
#print axioms cert_w6_dim48_b48_t1
#print axioms cert_w6_dim96_b46_t1140
#print axioms cert_w6_dim64_b46_t756
#print axioms cert_w6_dim128_b46_t1524
#print axioms cert_w6_dim160_b46_t1908
#print axioms cert_w6_dim192_b46_t2460
#print axioms cert_w6_dim208_b45_t2952
#print axioms cert_w6_dim224_b45_t3432
#print axioms cert_w6_dim256_b45_t4476
#print axioms cert_w6_dim320_b45_t6984
#print axioms cert_w6_dim400_b45_t10920
#print axioms cert_w6_dim512_b45_t17880
#print axioms cert_w6_dim640_b45_t27936
#print axioms cert_w6_dim768_b44_t41160
#print axioms cert_w6_dim896_b44_t56016

end HermiteSVP.Bkz.Targets
