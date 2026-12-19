import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt

/-!
# Parametric Target Library for `dim-64` (`entryBits = 80`, native `δ = 99/100`)

Instantiates `RiscvPrefixCertificate` for `dim-64` Deterministic Primal `BKZ-32`
(`T = 30`, Gauss–Seidel `N_GS = 3`, Blichfeldt 1914 bound, `γ = 5557 / 1000 = 5.557`) on top of
`BkzCoroutineExecution` with the Poisson-summation `θ₃` Chernoff–Gaussian enumeration bound (`c = 13`):
- Exact tight Poisson-`θ₃` Chernoff–Gaussian node upper bound `chernoffSpec_32.nodeUB`
  (`7.0655 × 10^29`, `~ 2^99.16`) and exact closed-form `cycleBound` (`W ≈ 4.55 × 10^41 < 2^139`)
  and exact `spaceBound` (`S = 5907195144`, `~ 5.91 Gbits`).
- Native `< 2^80` post-insertion entry bound via `postInsertBoundCheck99 64 64 32 (2^80) = true`.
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
    (h1 : maxDim ≤ 256) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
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
    (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hW : exactCyclesUpper cfg ch.nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBoundGS gammaBarRatBlich (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99Geom maxDim maxDim cfg.beta (2 ^ 80) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCapOf_le_exact cfg ch.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich_gs hkn (by omega) htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj hpost)

/-! ## Section 2: Poisson-`θ₃` Chernoff–Gaussian Spec for `β = 32` (`c = 13`) -/

private def r13Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1026 | 3 => 1035 | 4 => 1068 | 5 => 1147 | 6 => 1302 | 7 => 1568
  | 8 => 2009 | 9 => 1953 | 10 => 2270 | 11 => 2639 | 12 => 3067 | 13 => 3565 | 14 => 4144
  | 15 => 4817 | 16 => 5600 | 17 => 6509 | 18 => 7567 | 19 => 8796 | 20 => 10225 | 21 => 11886
  | 22 => 13817 | 23 => 16061 | 24 => 18671 | 25 => 21704 | 26 => 25230 | 27 => 29329
  | 28 => 34094 | 29 => 39633 | 30 => 46072 | 31 => 53558 | _ => 1024

private def r13TailCheck (u : Nat) : Bool :=
  if u < 11 then true
  else
    let q := r13Num u - 1
    decide (1024 ≤ r13Num u ∧ r13Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 13 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 13 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r13TailCheck_all : (List.range 32).all r13TailCheck = true := by decide

private theorem r13_ge_1024 (u : Nat) : 1024 ≤ r13Num u := by
  by_cases h : u < 32
  · have : (List.range 32).all (fun k => decide (1024 ≤ r13Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r13Num u = 1024 := by
      unfold r13Num
      split <;> first | omega | rfl
    omega

private theorem r13_spec (u : Nat) (hu : u < 32) :
    theta3 (((13 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r13Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h11 : u < 11
  · interval_cases u
    · exact theta3_le_rat_large (c := 13) (aLo := 208 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 153 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 113 / 16) (r := 1026 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 84 / 16) (r := 1035 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 62 / 16) (r := 1068 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 46 / 16) (r := 1147 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 34 / 16) (r := 1302 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 25 / 16) (r := 1568 / 1024) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 18 / 16) (r := 2009 / 1024) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 11) (q := 1952 / 1024) (r := 1953 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 15) (q := 2269 / 1024) (r := 2270 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r13TailCheck_all u (List.mem_range.mpr hu)
    unfold r13TailCheck at hchk
    simp only [h11, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 13) (qNum := r13Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ13 (u : Nat) : Rat := (r13Num u : Rat) / 1024
private def fP13 (u : Nat) : Rat := ((r13Num u - 1024 : Nat) : Rat) / 2048

private theorem exp13_le : Real.exp ((13 : Rat) : ℝ) ≤ ((442414 : Rat) : ℝ) := by
  simpa using exp_nat_le 13 442414 (by norm_num)

def nodeUB_beta32 : Nat := 706551595575765421599305532993

def chernoffSpec_32 : ChernoffSpec 32 where
  c := 13
  hc_pos := by decide
  fZ := fZ13
  fP := fP13
  hfZ_nn := fun u => by unfold fZ13; positivity
  hfP_nn := fun u => by unfold fP13; positivity
  hfZ := fun u hu => r13_spec u (by omega)
  hfP := fun u hu => by
    have h := r13_spec u (by omega)
    have hge := r13_ge_1024 u
    have hsub : ((r13Num u - 1024 : Nat) : ℝ) = (r13Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r13Num u - 1024 : Nat) : ℝ) = (r13Num u : ℝ) - (1024 : Nat))
    unfold fP13
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := nodeUB_beta32
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ13 fP13 31 : ℝ) := by
      have h1 := chernoffS_ge_one fZ13 fP13 (fun u => by unfold fZ13; positivity)
        (fun u => by unfold fP13; positivity) 31
      have h1R : (1 : ℝ) ≤ (chernoffS fZ13 fP13 31 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((13 : Rat) : ℝ) * (chernoffS fZ13 fP13 31 : ℝ) ≤
        ((442414 : Rat) : ℝ) * (chernoffS fZ13 fP13 31 : ℝ) :=
      mul_le_mul_of_nonneg_right exp13_le hSnn
    have hS : chernoffS fZ13 fP13 31 ≤ (chernoffSNatR r13Num 31 : Rat) / 2048 :=
      chernoffS_le_natR r13Num 31
    have hNat : 442414 * chernoffSNatR r13Num 31 ≤ 2048 * nodeUB_beta32 := by
      unfold nodeUB_beta32 chernoffSNatR chernoffHNatR r13Num; decide
    have hNatQ : ((442414 * chernoffSNatR r13Num 31 : Nat) : Rat) ≤
        ((2048 * nodeUB_beta32 : Nat) : Rat) := by exact_mod_cast hNat
    push_cast at hNatQ
    have hQ : (442414 : Rat) * chernoffS fZ13 fP13 31 ≤ (nodeUB_beta32 : Rat) := by linarith
    have hR : ((442414 : Rat) : ℝ) * (chernoffS fZ13 fP13 31 : ℝ) ≤ (nodeUB_beta32 : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

/-! ## Section 3: Blichfeldt + Gauss–Seidel Quality Certificate for `dim-64` `BKZ-32` (`T = 30`) -/

theorem target_blich_dim64_beta32_gs :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatBlich (99 / 100) k 32 30 ≤ (5557 : ℝ) / 1000 := by
  have hN : bkzNGS 64 32 = 3 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 32 : ℝ)) ^ 30 ≤ ((6 / 1048576 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 32) (T := 30) (gammaNum := 5557) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertBlich_32
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 6 / 1048576) (by norm_num) hcT
    6 2 (by omega) (28099 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

/-! ## Section 4: `dim-64` Flagship `BKZ-32` (`T = 30`, `γ = 5557/1000`) Certificate -/

def cfg_dim64_b32_t30 : BkzConfig := ⟨64, 32, 30⟩
def cycleBound_dim64_b32_t30 : Nat := 455017036534295388587916482275410230588527
def spaceBound_dim64_b32_t30 : Nat := 5907195144

theorem cert_dim64_b32_t30 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b32_t30)
      cycleBound_dim64_b32_t30 spaceBound_dim64_b32_t30 5557 1000 :=
  mkTargetCertBlichGS chernoffSpec_32
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b32_t30 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b32_t30 spaceBound_dim64_b32_t30 5557 1000
      (by decide) (by decide) (by unfold cfg_dim64_b32_t30 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b32_t30 chernoffSpec_32 nodeUB_beta32
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b32_t30; decide)
    target_blich_dim64_beta32_gs
    (by decide)

/-! ## Section 5: Poisson-`θ₃` Chernoff–Gaussian Spec for `β = 24` (`c = 9`) & `T = 29` Certificate -/

private def r9Num : Nat → Nat
  | 0 => 1025 | 1 => 1027 | 2 => 1040 | 3 => 1081 | 4 => 1174 | 5 => 1369 | 6 => 1501 | 7 => 1737
  | 8 => 2019 | 9 => 2347 | 10 => 2728 | 11 => 3171 | 12 => 3686 | 13 => 4284 | 14 => 4980
  | 15 => 5789 | 16 => 6730 | 17 => 7823 | 18 => 9094 | 19 => 10571 | 20 => 12288 | 21 => 14285
  | 22 => 16605 | 23 => 19303 | _ => 1024

private def r9TailCheck (u : Nat) : Bool :=
  if u < 10 then true
  else
    let q := r9Num u - 1
    decide (1024 ≤ r9Num u ∧ r9Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 9 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 9 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r9TailCheck_all : (List.range 24).all r9TailCheck = true := by decide

private theorem r9_ge_1024 (u : Nat) : 1024 ≤ r9Num u := by
  by_cases h : u < 24
  · have : (List.range 24).all (fun k => decide (1024 ≤ r9Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r9Num u = 1024 := by
      unfold r9Num
      split <;> first | omega | rfl
    omega

private theorem r9_spec (u : Nat) (hu : u < 24) :
    theta3 (((9 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r9Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h10 : u < 10
  · interval_cases u
    · exact theta3_le_rat_large (c := 9) (aLo := 9) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 53 / 8) (r := 1027 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 39 / 8) (r := 1040 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 29 / 8) (r := 1081 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 43 / 16) (r := 1174 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 31 / 16) (r := 1369 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 6) (q := 1493 / 1024) (r := 1501 / 1024) (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 9) (q := 1736 / 1024) (r := 1737 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 12) (q := 2018 / 1024) (r := 2019 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 16) (q := 2346 / 1024) (r := 2347 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r9TailCheck_all u (List.mem_range.mpr hu)
    unfold r9TailCheck at hchk
    simp only [h10, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 9) (qNum := r9Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ9 (u : Nat) : Rat := (r9Num u : Rat) / 1024
private def fP9 (u : Nat) : Rat := ((r9Num u - 1024 : Nat) : Rat) / 2048

private theorem exp9_le : Real.exp ((9 : Rat) : ℝ) ≤ ((8104 : Rat) : ℝ) := by
  simpa using exp_nat_le 9 8104 (by norm_num)

def nodeUB_beta24 : Nat := 373984748009057991

def chernoffSpec_24 : ChernoffSpec 24 where
  c := 9
  hc_pos := by decide
  fZ := fZ9
  fP := fP9
  hfZ_nn := fun u => by unfold fZ9; positivity
  hfP_nn := fun u => by unfold fP9; positivity
  hfZ := fun u hu => r9_spec u (by omega)
  hfP := fun u hu => by
    have h := r9_spec u (by omega)
    have hge := r9_ge_1024 u
    have hsub : ((r9Num u - 1024 : Nat) : ℝ) = (r9Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r9Num u - 1024 : Nat) : ℝ) = (r9Num u : ℝ) - (1024 : Nat))
    unfold fP9
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := nodeUB_beta24
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ9 fP9 23 : ℝ) := by
      have h1 := chernoffS_ge_one fZ9 fP9 (fun u => by unfold fZ9; positivity)
        (fun u => by unfold fP9; positivity) 23
      have h1R : (1 : ℝ) ≤ (chernoffS fZ9 fP9 23 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((9 : Rat) : ℝ) * (chernoffS fZ9 fP9 23 : ℝ) ≤
        ((8104 : Rat) : ℝ) * (chernoffS fZ9 fP9 23 : ℝ) :=
      mul_le_mul_of_nonneg_right exp9_le hSnn
    have hS : chernoffS fZ9 fP9 23 ≤ (chernoffSNatR r9Num 23 : Rat) / 2048 :=
      chernoffS_le_natR r9Num 23
    have hNat : 8104 * chernoffSNatR r9Num 23 ≤ 2048 * nodeUB_beta24 := by
      unfold nodeUB_beta24 chernoffSNatR chernoffHNatR r9Num; decide
    have hNatQ : ((8104 * chernoffSNatR r9Num 23 : Nat) : Rat) ≤
        ((2048 * nodeUB_beta24 : Nat) : Rat) := by exact_mod_cast hNat
    push_cast at hNatQ
    have hQ : (8104 : Rat) * chernoffS fZ9 fP9 23 ≤ (nodeUB_beta24 : Rat) := by linarith
    have hR : ((8104 : Rat) : ℝ) * (chernoffS fZ9 fP9 23 : ℝ) ≤ (nodeUB_beta24 : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

theorem target_blich_dim64_beta24_gs :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatBlich (99 / 100) k 24 29 ≤ (7269 : ℝ) / 1000 := by
  have hN : bkzNGS 64 24 = 3 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 24 : ℝ)) ^ 29 ≤ ((9 / 1048576 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 24) (T := 29) (gammaNum := 7269) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertBlich_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 9 / 1048576) (by norm_num) hcT
    6 2 (by omega) (32499 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

def cfg_dim64_b24_t29 : BkzConfig := ⟨64, 24, 29⟩
def cycleBound_dim64_b24_t29 : Nat := 179321014575207880517999059826
def spaceBound_dim64_b24_t29 : Nat := 5885112584

theorem cert_dim64_b24_t29 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b24_t29)
      cycleBound_dim64_b24_t29 spaceBound_dim64_b24_t29 7269 1000 :=
  mkTargetCertBlichGS chernoffSpec_24
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b24_t29 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b24_t29 spaceBound_dim64_b24_t29 7269 1000
      (by decide) (by decide) (by unfold cfg_dim64_b24_t29 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b24_t29 chernoffSpec_24 nodeUB_beta24
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b24_t29; decide)
    target_blich_dim64_beta24_gs
    (by decide)

/-! ## Section 6: Poisson-`θ₃` Chernoff–Gaussian Spec for `β = 36` (`c = 15`) & `T = 18` Certificate -/

private def r15Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1025 | 3 => 1029 | 4 => 1049 | 5 => 1102 | 6 => 1221 | 7 => 1424
  | 8 => 1566 | 9 => 1818 | 10 => 2113 | 11 => 2457 | 12 => 2855 | 13 => 3319 | 14 => 3858
  | 15 => 4485 | 16 => 5213 | 17 => 6060 | 18 => 7044 | 19 => 8189 | 20 => 9519 | 21 => 11065
  | 22 => 12863 | 23 => 14952 | 24 => 17381 | 25 => 20205 | 26 => 23488 | 27 => 27304
  | 28 => 31740 | 29 => 36897 | 30 => 42891 | 31 => 49860 | 32 => 57961 | 33 => 67378
  | 34 => 78325 | 35 => 91050 | _ => 1024

private def r15TailCheck (u : Nat) : Bool :=
  if u < 12 then true
  else
    let q := r15Num u - 1
    decide (1024 ≤ r15Num u ∧ r15Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 15 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 15 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r15TailCheck_all : (List.range 36).all r15TailCheck = true := by decide

private theorem r15_ge_1024 (u : Nat) : 1024 ≤ r15Num u := by
  by_cases h : u < 36
  · have : (List.range 36).all (fun k => decide (1024 ≤ r15Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r15Num u = 1024 := by
      unfold r15Num
      split <;> first | omega | rfl
    omega

private theorem r15_spec (u : Nat) (hu : u < 36) :
    theta3 (((15 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r15Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h12 : u < 12
  · interval_cases u
    · exact theta3_le_rat_large (c := 15) (aLo := 15) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 15) (aLo := 177 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 15) (aLo := 131 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 15) (aLo := 97 / 16) (r := 1029 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 15) (aLo := 71 / 16) (r := 1049 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 15) (aLo := 53 / 16) (r := 1102 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 15) (aLo := 39 / 16) (r := 1221 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 15) (aLo := 29 / 16) (r := 1424 / 1024) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 15) (yLo := 7) (q := 1563 / 1024) (r := 1566 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 15) (yLo := 9) (q := 1817 / 1024) (r := 1818 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 15) (yLo := 13) (q := 2112 / 1024) (r := 2113 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 15) (yLo := 18) (q := 2456 / 1024) (r := 2457 / 1024) (by norm_num) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r15TailCheck_all u (List.mem_range.mpr hu)
    unfold r15TailCheck at hchk
    simp only [h12, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 15) (qNum := r15Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ15 (u : Nat) : Rat := (r15Num u : Rat) / 1024
private def fP15 (u : Nat) : Rat := ((r15Num u - 1024 : Nat) : Rat) / 2048

private theorem exp15_le : Real.exp ((15 : Rat) : ℝ) ≤ ((3269018 : Rat) : ℝ) := by
  simpa using exp_nat_le 15 3269018 (by norm_num)

def nodeUB_beta36 : Nat := 17143087608909550054089445593719633686

def chernoffSpec_36 : ChernoffSpec 36 where
  c := 15
  hc_pos := by decide
  fZ := fZ15
  fP := fP15
  hfZ_nn := fun u => by unfold fZ15; positivity
  hfP_nn := fun u => by unfold fP15; positivity
  hfZ := fun u hu => r15_spec u (by omega)
  hfP := fun u hu => by
    have h := r15_spec u (by omega)
    have hge := r15_ge_1024 u
    have hsub : ((r15Num u - 1024 : Nat) : ℝ) = (r15Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r15Num u - 1024 : Nat) : ℝ) = (r15Num u : ℝ) - (1024 : Nat))
    unfold fP15
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := nodeUB_beta36
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ15 fP15 35 : ℝ) := by
      have h1 := chernoffS_ge_one fZ15 fP15 (fun u => by unfold fZ15; positivity)
        (fun u => by unfold fP15; positivity) 35
      have h1R : (1 : ℝ) ≤ (chernoffS fZ15 fP15 35 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((15 : Rat) : ℝ) * (chernoffS fZ15 fP15 35 : ℝ) ≤
        ((3269018 : Rat) : ℝ) * (chernoffS fZ15 fP15 35 : ℝ) :=
      mul_le_mul_of_nonneg_right exp15_le hSnn
    have hS : chernoffS fZ15 fP15 35 ≤ (chernoffSNatR r15Num 35 : Rat) / 2048 :=
      chernoffS_le_natR r15Num 35
    have hNat : 3269018 * chernoffSNatR r15Num 35 ≤ 2048 * nodeUB_beta36 := by
      unfold nodeUB_beta36 chernoffSNatR chernoffHNatR r15Num; decide
    have hNatQ : ((3269018 * chernoffSNatR r15Num 35 : Nat) : Rat) ≤
        ((2048 * nodeUB_beta36 : Nat) : Rat) := by exact_mod_cast hNat
    push_cast at hNatQ
    have hQ : (3269018 : Rat) * chernoffS fZ15 fP15 35 ≤ (nodeUB_beta36 : Rat) := by linarith
    have hR : ((3269018 : Rat) : ℝ) * (chernoffS fZ15 fP15 35 : ℝ) ≤ (nodeUB_beta36 : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

theorem target_blich_dim64_beta36_gs :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatBlich (99 / 100) k 36 18 ≤ (5037 : ℝ) / 1000 := by
  have hN : bkzNGS 64 36 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 36 : ℝ)) ^ 18 ≤ ((1 / 262144 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_blich_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 36) (T := 18) (gammaNum := 5037) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertBlich_36
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 262144) (by norm_num) hcT
    7 2 (by omega) (26489 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlich])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

def cfg_dim64_b36_t18 : BkzConfig := ⟨64, 36, 18⟩
def cycleBound_dim64_b36_t18 : Nat := 7389725068242369567274046167241758403111496926899
def spaceBound_dim64_b36_t18 : Nat := 5920399112

theorem cert_dim64_b36_t18 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b36_t18)
      cycleBound_dim64_b36_t18 spaceBound_dim64_b36_t18 5037 1000 :=
  mkTargetCertBlichGS chernoffSpec_36
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b36_t18 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b36_t18 spaceBound_dim64_b36_t18 5037 1000
      (by decide) (by decide) (by unfold cfg_dim64_b36_t18 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b36_t18 chernoffSpec_36 nodeUB_beta36
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b36_t18; decide)
    target_blich_dim64_beta36_gs
    (by decide)

#print axioms cert_dim64_b36_t18

end HermiteSVP.Bkz.Targets
