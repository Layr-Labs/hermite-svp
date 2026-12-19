import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.BkzCECerts

/-!
# Parametric Target Library for `dim-64` (`entryBits = 89`, native `δ = 99/100`)

Instantiates `RiscvPrefixCertificate` for `dim-64` Deterministic Primal BKZ with block sizes
`β ∈ {46, 47, 48}` (Gauss–Seidel `N_GS = 2`, Blichfeldt 1914 bound, Poisson-summation `θ₃`
Chernoff–Gaussian enumeration bound `c = 20`):
- `BKZ-46` (`T = 18`): `γ = 4.202`, `W ≈ 7.48 × 10^71`, `S ≈ 5.97 Gbits`
- `BKZ-47` (`T = 18`): `γ = 4.142`, `W ≈ 3.08 × 10^74`, `S ≈ 5.97 Gbits`
- `BKZ-48` (`T = 14`): `γ = 4.087`, `W ≈ 1.15 × 10^77 < 2^256`, `S ≈ 5.98 Gbits`
- Native `< 2^89` post-insertion entry bound via `postInsertBoundCheck99Geom 64 64 β (2^89) = true`.
- Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace HermiteSVP.Bkz.Targets

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.CoroutineExecution HermiteSVP.Bkz.Chernoff

/-! ## Section 1: Closed-Form Cycle/Space Helpers & Fast Pure-`Nat` `θ₃` Chernoff Builder -/

/-- Exact closed-form cycle upper bound using `CellRiscv64.final_room`
(`coreBudget ≤ 178491029137051244062019`) and a proven `ChernoffSpec` `nodeUB`. -/
def exactCyclesUpper (cfg : BkzConfig) (nodeUB : Nat) : Nat :=
  let coreHi := 178491029137051244062019
  let enumB := blk03CyclesBound cfg + blk04CyclesBound cfg + 3 * enumNodeCycles cfg * nodeUB + 64
  let posStep := enumB + insertCyclesCap cfg + coreHi + 64
  let tourB := (cfg.maxDim - 1) * posStep + 20
  coreHi + 36 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCapOf_le_exact (cfg : BkzConfig) (nodeUB : Nat) :
    bkzTotalCyclesCapOf cfg nodeUB ≤ exactCyclesUpper cfg nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 178491029137051244062019 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  unfold bkzTotalCyclesCapOf tourCapOf posStepCapOf enumCyclesBoundOf exactCyclesUpper
  dsimp only
  generalize CellRiscv64.coreBudget = cb at hcore ⊢
  have h1 :
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + cb + 64 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + 178491029137051244062019 + 64 := by
    omega
  have h2 := Nat.mul_le_mul_left (cfg.maxDim - 1) h1
  have h3 := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right h2 20)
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

private def chernoffHNatR (r : Nat → Nat) : Nat → Nat
  | 0 => 1024
  | 1 => 1024
  | u + 2 => 1024 + (r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024

private def chernoffSNatR (r : Nat → Nat) : Nat → Nat
  | 0 => 2048
  | u + 1 => 2048 + chernoffSNatR r u + ((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024

private theorem chernoffH_le_natR (r : Nat → Nat) :
    ∀ u, chernoffH (fun k => (r k : Rat) / 1024) u ≤ (chernoffHNatR r u : Rat) / 1024
  | 0 => by simp [chernoffH, chernoffHNatR]
  | 1 => by simp [chernoffH, chernoffHNatR]
  | u + 2 => by
    unfold chernoffH chernoffHNatR
    have ih := chernoffH_le_natR r (u + 1)
    have hmul : ((r (u + 1) : Rat) / 1024) *
        chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
        ((r (u + 1) : Rat) / 1024) * ((chernoffHNatR r (u + 1) : Rat) / 1024) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hdiv : r (u + 1) * chernoffHNatR r (u + 1) ≤
        1024 * ((r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024) := by
      omega
    have hdivQ : ((r (u + 1) * chernoffHNatR r (u + 1) : Nat) : Rat) ≤
        ((1024 * ((r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
      exact_mod_cast hdiv
    push_cast at hdivQ ⊢
    linarith

private theorem chernoffS_le_natR (r : Nat → Nat) :
    ∀ u, chernoffS (fun k => (r k : Rat) / 1024) (fun k => ((r k - 1024 : Nat) : Rat) / 2048) u ≤
      (chernoffSNatR r u : Rat) / 2048
  | 0 => by simp [chernoffS, chernoffSNatR]
  | u + 1 => by
    unfold chernoffS chernoffSNatR
    have ihS := chernoffS_le_natR r u
    have ihH := chernoffH_le_natR r (u + 1)
    have hmul : (((r (u + 1) - 1024 : Nat) : Rat) / 2048) *
        chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
        (((r (u + 1) - 1024 : Nat) : Rat) / 2048) * ((chernoffHNatR r (u + 1) : Rat) / 1024) :=
      mul_le_mul_of_nonneg_left ihH (by positivity)
    have hdiv : (r (u + 1) - 1024) * chernoffHNatR r (u + 1) ≤
        1024 * (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024) := by
      omega
    have hdivQ : (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) : Nat) : Rat) ≤
        ((1024 * (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
      exact_mod_cast hdiv
    push_cast at hdivQ ⊢
    linarith

private theorem theta3_le_nat_tail {cNat qNum u : Nat} (hc : 0 < cNat)
    (hsq : 3141593 * 1048576 * 50 ^ u ≤ 1000000 * cNat * qNum ^ 2 * 37 ^ u)
    (hy20 : 20 * 10000 * cNat * 37 ^ u ≤ 98696 * 50 ^ u)
    (hq_lt : qNum ≤ 10000000) :
    theta3 (((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ ((((qNum + 1 : Nat) : Rat) / 1024 : Rat) : ℝ) := by
  apply theta3_le_rat_small (c := (cNat : Rat)) (yLo := 20) (q := (qNum : Rat) / 1024)
    (r := ((qNum + 1 : Nat) : Rat) / 1024) (by exact_mod_cast hc) (by decide) (by positivity) u
  · have hQ : ((3141593 * 1048576 * 50 ^ u : Nat) : Rat) ≤
        ((1000000 * cNat * qNum ^ 2 * 37 ^ u : Nat) : Rat) := by exact_mod_cast hsq
    push_cast at hQ
    have : (3141593 / 1000000 : Rat) * 50 ^ u * (1000000 * 1048576) ≤
        ((qNum : Rat) / 1024) ^ 2 * (cNat : Rat) * 37 ^ u * (1000000 * 1048576) := by linarith
    nlinarith
  · have hQ : ((20 * 10000 * cNat * 37 ^ u : Nat) : Rat) ≤
        ((98696 * 50 ^ u : Nat) : Rat) := by exact_mod_cast hy20
    push_cast at hQ
    have : (20 : Rat) * (cNat : Rat) * 37 ^ u * 10000 ≤ (98696 / 10000 : Rat) * 50 ^ u * 10000 := by
      linarith
    nlinarith
  · have hE20 : (2 : Rat) / ((1 + ((20 : Rat) / 4) + ((20 : Rat) / 4) ^ 2 / 2 +
        ((20 : Rat) / 4) ^ 3 / 6 + ((20 : Rat) / 4) ^ 4 / 24 + ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1) ≤
        1 / 10000000 := by norm_num
    have hqQ : (qNum : Rat) ≤ 10000000 := by exact_mod_cast hq_lt
    have hq_nn : (0 : Rat) ≤ (qNum : Rat) / 1024 := by positivity
    have hmul : ((qNum : Rat) / 1024) * (1 + (2 : Rat) / ((1 + ((20 : Rat) / 4) +
        ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 + ((20 : Rat) / 4) ^ 4 / 24 +
        ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1)) ≤ ((qNum : Rat) / 1024) * (1 + 1 / 10000000) :=
      mul_le_mul_of_nonneg_left (by linarith) hq_nn
    push_cast
    linarith

private theorem mkSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 64) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (20560 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem mkTargetCertBlichGS {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {cfg : BkzConfig} (ch : ChernoffSpec cfg.beta)
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hW : exactCyclesUpper cfg ch.nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBoundGS gammaBarRatBlich (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99Geom maxDim maxDim cfg.beta (2 ^ 89) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch hβ2 hβ48 htours1 htours_lt
    ((bkzTotalCyclesCapOf_le_exact cfg ch.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich_gs hkn hβ48 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj hpost)

/-! ## Section 2: Shared Poisson-`θ₃` Chernoff–Gaussian Table (`c = 20`, `u < 48`) -/

private def r20Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1025 | 3 => 1025 | 4 => 1030 | 5 => 1049 | 6 => 1107 | 7 => 1235
  | 8 => 1455 | 9 => 1577 | 10 => 1830 | 11 => 2128 | 12 => 2473 | 13 => 2875 | 14 => 3341 | 15 => 3884
  | 16 => 4515 | 17 => 5248 | 18 => 6101 | 19 => 7092 | 20 => 8244 | 21 => 9583 | 22 => 11140 | 23 => 12949
  | 24 => 15053 | 25 => 17498 | 26 => 20341 | 27 => 23646 | 28 => 27488 | 29 => 31954 | 30 => 37145 | 31 => 43180
  | 32 => 50196 | 33 => 58351 | 34 => 67831 | 35 => 78852 | 36 => 91663 | 37 => 106556 | 38 => 123869 | 39 => 143995
  | 40 => 167390 | 41 => 194587 | 42 => 226202 | 43 => 262954 | 44 => 305678 | 45 => 355343 | 46 => 413078 | 47 => 480193
  | _ => 1024

private def r20TailCheck (u : Nat) : Bool :=
  if u < 13 then true
  else
    let q := r20Num u - 1
    decide (1024 ≤ r20Num u ∧ r20Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 20 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 20 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r20TailCheck_all : (List.range 48).all r20TailCheck = true := by decide

private theorem r20_ge_1024 (u : Nat) : 1024 ≤ r20Num u := by
  by_cases h : u < 48
  · have : (List.range 48).all (fun k => decide (1024 ≤ r20Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r20Num u = 1024 := by
      unfold r20Num
      split <;> first | omega | rfl
    omega

private theorem r20_spec (u : Nat) (hu : u < 48) :
    theta3 (((20 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r20Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h13 : u < 13
  · interval_cases u
    · exact theta3_le_rat_large (c := 20) (aLo := 20) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 59 / 4) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 175 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 129 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 95 / 16) (r := 1030 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 71 / 16) (r := 1049 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 13 / 4) (r := 1107 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 19 / 8) (r := 1235 / 1024) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 7 / 4) (r := 1455 / 1024) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 7) (q := 1574 / 1024) (r := 1577 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 10) (q := 1829 / 1024) (r := 1830 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 13) (q := 2127 / 1024) (r := 2128 / 1024) (by norm_num) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 18) (q := 2472 / 1024) (r := 2473 / 1024) (by norm_num) (by norm_num) (by norm_num) 12 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r20TailCheck_all u (List.mem_range.mpr hu)
    unfold r20TailCheck at hchk
    simp only [h13, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 20) (qNum := r20Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ20 (u : Nat) : Rat := (r20Num u : Rat) / 1024
private def fP20 (u : Nat) : Rat := ((r20Num u - 1024 : Nat) : Rat) / 2048

private theorem exp20_le : Real.exp ((20 : Rat) : ℝ) ≤ ((485165196 : Rat) : ℝ) := by
  simpa using exp_nat_le 20 485165196 (by norm_num)

private def mkChernoffSpec20 (beta : Nat) (hβ48 : beta ≤ 48) (ub : Nat)
    (hNat : 485165196 * chernoffSNatR r20Num (beta - 1) ≤ 2048 * ub) :
    ChernoffSpec beta where
  c := 20
  hc_pos := by decide
  fZ := fZ20
  fP := fP20
  hfZ_nn := fun u => by unfold fZ20; positivity
  hfP_nn := fun u => by unfold fP20; positivity
  hfZ := fun u hu => r20_spec u (by omega)
  hfP := fun u hu => by
    have h := r20_spec u (by omega)
    have hge := r20_ge_1024 u
    have hsub : ((r20Num u - 1024 : Nat) : ℝ) = (r20Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r20Num u - 1024 : Nat) : ℝ) = (r20Num u : ℝ) - (1024 : Nat))
    unfold fP20
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := ub
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ20 fP20 (beta - 1) : ℝ) := by
      have h1 := chernoffS_ge_one fZ20 fP20 (fun u => by unfold fZ20; positivity)
        (fun u => by unfold fP20; positivity) (beta - 1)
      have h1R : (1 : ℝ) ≤ (chernoffS fZ20 fP20 (beta - 1) : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((20 : Rat) : ℝ) * (chernoffS fZ20 fP20 (beta - 1) : ℝ) ≤
        ((485165196 : Rat) : ℝ) * (chernoffS fZ20 fP20 (beta - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right exp20_le hSnn
    have hS : chernoffS fZ20 fP20 (beta - 1) ≤ (chernoffSNatR r20Num (beta - 1) : Rat) / 2048 :=
      chernoffS_le_natR r20Num (beta - 1)
    have hNatQ : ((485165196 * chernoffSNatR r20Num (beta - 1) : Nat) : Rat) ≤
        ((2048 * ub : Nat) : Rat) := by exact_mod_cast hNat
    push_cast at hNatQ
    have hQ : (485165196 : Rat) * chernoffS fZ20 fP20 (beta - 1) ≤ (ub : Rat) := by linarith
    have hR : ((485165196 : Rat) : ℝ) * (chernoffS fZ20 fP20 (beta - 1) : ℝ) ≤ (ub : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

/-! ## Section 3: `dim-64` BKZ-46 (`T = 18`, `γ = 4.202`, `W ≈ 7.48e71`, `S ≈ 5.97 Gbits`) -/

def nodeUB_beta46 : Nat := 1152493612803318532402039971860189139926125011793604724842898

def chernoffSpec_46 : ChernoffSpec 46 :=
  mkChernoffSpec20 46 (by decide) nodeUB_beta46
    (by unfold nodeUB_beta46 chernoffSNatR chernoffHNatR r20Num; decide)

theorem target_blich_dim64_beta46_gs :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatBlich (99 / 100) k 46 18 ≤ (4202 : ℝ) / 1000 := by
  have hN : bkzNGS 64 46 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 46 : ℝ)) ^ 18 ≤ ((1 / 262144 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 46) (T := 18) (gammaNum := 4202) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertBlich_46
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 262144) (by norm_num) hcT
    7 2 (by omega) (23518 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

def cfg_dim64_b46_t18 : BkzConfig := ⟨64, 46, 18⟩
def cycleBound_dim64_b46_t18 : Nat := 747827978064590481262461575097116812137372471977547293530188822554563327
def spaceBound_dim64_b46_t18 : Nat := 5968670728

theorem cert_dim64_b46_t18 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b46_t18)
      cycleBound_dim64_b46_t18 spaceBound_dim64_b46_t18 4202 1000 :=
  mkTargetCertBlichGS chernoffSpec_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b46_t18 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b46_t18 spaceBound_dim64_b46_t18 4202 1000
      (by decide) (by decide) (by unfold cfg_dim64_b46_t18 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b46_t18 chernoffSpec_46 mkChernoffSpec20 nodeUB_beta46
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b46_t18; decide)
    target_blich_dim64_beta46_gs
    (by decide)

/-! ## Section 4: `dim-64` BKZ-47 (`T = 18`, `γ = 4.142`, `W ≈ 3.08e74`, `S ≈ 5.97 Gbits`) -/

def nodeUB_beta47 : Nat := 464911871669501184304267448726624228068753776974291069333531496

def chernoffSpec_47 : ChernoffSpec 47 :=
  mkChernoffSpec20 47 (by decide) nodeUB_beta47
    (by unfold nodeUB_beta47 chernoffSNatR chernoffHNatR r20Num; decide)

theorem target_blich_dim64_beta47_gs :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatBlich (99 / 100) k 47 18 ≤ (4142 : ℝ) / 1000 := by
  have hN : bkzNGS 64 47 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 47 : ℝ)) ^ 18 ≤ ((1 / 262144 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 47) (T := 18) (gammaNum := 4142) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertBlich_47
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 262144) (by norm_num) hcT
    7 2 (by omega) (23284 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

def cfg_dim64_b47_t18 : BkzConfig := ⟨64, 47, 18⟩
def cycleBound_dim64_b47_t18 : Nat := 307878095143426315525525566722357723393804431796777061507941389485414794821
def spaceBound_dim64_b47_t18 : Nat := 5973485192

theorem cert_dim64_b47_t18 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b47_t18)
      cycleBound_dim64_b47_t18 spaceBound_dim64_b47_t18 4142 1000 :=
  mkTargetCertBlichGS chernoffSpec_47
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b47_t18 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b47_t18 spaceBound_dim64_b47_t18 4142 1000
      (by decide) (by decide) (by unfold cfg_dim64_b47_t18 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b47_t18 chernoffSpec_47 mkChernoffSpec20 nodeUB_beta47
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b47_t18; decide)
    target_blich_dim64_beta47_gs
    (by decide)

/-! ## Section 5: `dim-64` BKZ-48 (`T = 14`, `γ = 4.087`, `W ≈ 1.15e77 < 2^256`, `S ≈ 5.98 Gbits`) -/

def nodeUB_beta48 : Nat := 218015064836516388861932713873421746043963947682241939447055185766

def chernoffSpec_48 : ChernoffSpec 48 :=
  mkChernoffSpec20 48 (by decide) nodeUB_beta48
    (by unfold nodeUB_beta48 chernoffSNatR chernoffHNatR r20Num; decide)

theorem target_blich_dim64_beta48_gs :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatBlich (99 / 100) k 48 14 ≤ (4087 : ℝ) / 1000 := by
  have hN : bkzNGS 64 48 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 48 : ℝ)) ^ 14 ≤ ((1 / 16384 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 48) (T := 14) (gammaNum := 4087) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertBlich_48
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 16384) (by norm_num) hcT
    7 2 (by omega) (23063 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

def cfg_dim64_b48_t14 : BkzConfig := ⟨64, 48, 14⟩
def cycleBound_dim64_b48_t14 : Nat := 114556203623500868777488434617211033868242394453585564499072257717855119869207
def spaceBound_dim64_b48_t14 : Nat := 5978397960

theorem cert_dim64_b48_t14 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b48_t14)
      cycleBound_dim64_b48_t14 spaceBound_dim64_b48_t14 4087 1000 :=
  mkTargetCertBlichGS chernoffSpec_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b48_t14 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b48_t14 spaceBound_dim64_b48_t14 4087 1000
      (by decide) (by decide) (by unfold cfg_dim64_b48_t14 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b48_t14 chernoffSpec_48 mkChernoffSpec20 nodeUB_beta48
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b48_t14; decide)
    target_blich_dim64_beta48_gs
    (by decide)

#print axioms cert_dim64_b46_t18
#print axioms cert_dim64_b47_t18

/-! ## Section 6: Self-Contained Cohn–Elkies + Gauss–Seidel Targets (`dim-50..64`, `5.98 Gb`) -/

private theorem mkTargetCertCEGS {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {cfg : BkzConfig} (ch : ChernoffSpec cfg.beta)
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hW : exactCyclesUpper cfg ch.nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99Geom maxDim maxDim cfg.beta (2 ^ 89) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch hβ2 hβ48 htours1 htours_lt
    ((bkzTotalCyclesCapOf_le_exact cfg ch.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_ce_gs hkn (by omega) htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj hpost)

def cfg_dim50_b48_t14 : BkzConfig := ⟨50, 48, 14⟩
def cycleBound_dim50_b48_t14 : Nat := 54722660254023117580930741390828690286425346159449277826664815329107294989579
def spaceBound_dim50_b48_t14 : Nat := 5953954440

theorem cert_ce_gs_dim50_b48_t14 :
    RiscvPrefixCertificate 50 (bkzImage cfg_dim50_b48_t14)
      cycleBound_dim50_b48_t14 spaceBound_dim50_b48_t14 3077 1000 :=
  mkTargetCertCEGS chernoffSpec_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim50_b48_t14 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 50 cfg_dim50_b48_t14 spaceBound_dim50_b48_t14 3077 1000
      (by decide) (by decide) (by unfold cfg_dim50_b48_t14 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim50_b48_t14 chernoffSpec_48 mkChernoffSpec20 nodeUB_beta48
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim50_b48_t14; decide)
    target_ce_gs_dim50_beta48_t14
    (by decide)

def cfg_dim56_b48_t14 : BkzConfig := ⟨56, 48, 14⟩
def cycleBound_dim56_b48_t14 : Nat := 76948231908449374344495174263590498407101636382677479311669838656061972694487
def spaceBound_dim56_b48_t14 : Nat := 5964340232

theorem cert_ce_gs_dim56_b48_t14 :
    RiscvPrefixCertificate 56 (bkzImage cfg_dim56_b48_t14)
      cycleBound_dim56_b48_t14 spaceBound_dim56_b48_t14 3433 1000 :=
  mkTargetCertCEGS chernoffSpec_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim56_b48_t14 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 56 cfg_dim56_b48_t14 spaceBound_dim56_b48_t14 3433 1000
      (by decide) (by decide) (by unfold cfg_dim56_b48_t14 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim56_b48_t14 chernoffSpec_48 mkChernoffSpec20 nodeUB_beta48
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim56_b48_t14; decide)
    target_ce_gs_dim56_beta48_t14
    (by decide)

def cfg_dim60_b48_t14 : BkzConfig := ⟨60, 48, 14⟩
def cycleBound_dim60_b48_t14 : Nat := 94508955080869036282877792624225204440902607638288523082089122180896245914975
def spaceBound_dim60_b48_t14 : Nat := 5971368072

theorem cert_ce_gs_dim60_b48_t14 :
    RiscvPrefixCertificate 60 (bkzImage cfg_dim60_b48_t14)
      cycleBound_dim60_b48_t14 spaceBound_dim60_b48_t14 1849 500 :=
  mkTargetCertCEGS chernoffSpec_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim60_b48_t14 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 60 cfg_dim60_b48_t14 spaceBound_dim60_b48_t14 1849 500
      (by decide) (by decide) (by unfold cfg_dim60_b48_t14 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim60_b48_t14 chernoffSpec_48 mkChernoffSpec20 nodeUB_beta48
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim60_b48_t14; decide)
    target_ce_gs_dim60_beta48_t14
    (by decide)

theorem cert_ce_gs_dim64_b48_t14 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b48_t14)
      cycleBound_dim64_b48_t14 spaceBound_dim64_b48_t14 3987 1000 :=
  mkTargetCertCEGS chernoffSpec_48
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b48_t14 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b48_t14 spaceBound_dim64_b48_t14 3987 1000
      (by decide) (by decide) (by unfold cfg_dim64_b48_t14 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b48_t14 chernoffSpec_48 mkChernoffSpec20 nodeUB_beta48
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b48_t14; decide)
    target_ce_gs_dim64_beta48_t14
    (by decide)

theorem cert_ce_gs_dim64_b46_t18 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b46_t18)
      cycleBound_dim64_b46_t18 spaceBound_dim64_b46_t18 4091 1000 :=
  mkTargetCertCEGS chernoffSpec_46
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b46_t18 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b46_t18 spaceBound_dim64_b46_t18 4091 1000
      (by decide) (by decide) (by unfold cfg_dim64_b46_t18 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b46_t18 chernoffSpec_46 mkChernoffSpec20 nodeUB_beta46
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b46_t18; decide)
    target_ce_gs_dim64_beta46_t18
    (by decide)

#print axioms cert_ce_gs_dim50_b48_t14
#print axioms cert_ce_gs_dim56_b48_t14
#print axioms cert_ce_gs_dim60_b48_t14
#print axioms cert_ce_gs_dim64_b48_t14
#print axioms cert_ce_gs_dim64_b46_t18

end HermiteSVP.Bkz.Targets
