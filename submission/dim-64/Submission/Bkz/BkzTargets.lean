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
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 80) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCapOf_le_exact cfg ch.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich_gs hkn (by omega) htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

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

#print axioms cert_dim64_b32_t30

end HermiteSVP.Bkz.Targets
