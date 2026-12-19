import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt

/-!
# Parametric Target Library for `dim-1024` (`entryBits = 544`, native `δ = 99/100`)

Instantiates `RiscvPrefixCertificate` for `dim-1024` Deterministic Primal BKZ-43
(`T = 74904`, Blichfeldt 1914 bound, `γ = 8361030641 / 1`) on top of
`BkzCoroutineExecution` with the Chernoff–Gaussian enumeration bound (`c = 17`):
- Exact tight Chernoff–Gaussian node upper bound `chernoffSpec_43.nodeUB`
  (`3.318 × 10^55`, a `~10^{17}×` reduction over the raw product bound) and exact closed-form
  `cycleBound` (`W ≈ 1.202 × 10^76 < 2^256`) and exact `spaceBound` (`S = 2386118434568 < 2^60`).
- Native `< 2^544` post-insertion entry bound via `postInsertBoundCheck99 1024 1024 43 (2^544) = true`.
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

/-! ## Section 1: Closed-Form Cycle/Space Helpers & Fast Chernoff Spec Builder -/

/-- Exact closed-form cycle upper bound using `CellRiscv64.final_room`
(`coreBudget ≤ 805782724422417952356658250755`) and a proven `ChernoffSpec` `nodeUB`. -/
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

private theorem sqrt_pi_div_nat_alpha_le {cNat qNum u : Nat} (hc : 0 < cNat)
    (hcheck : 3141593 * 1048576 * 50 ^ u ≤ 1000000 * cNat * qNum ^ 2 * 37 ^ u) :
    Real.sqrt (Real.pi / ((cNat : Rat) : ℝ) * (((50 : ℝ) / 37) ^ u)) ≤
      (((qNum : Rat) / 1024 : Rat) : ℝ) := by
  apply sqrt_pi_div_c_alpha_le (c := (cNat : Rat)) (q := (qNum : Rat) / 1024)
    (by exact_mod_cast hc) (by positivity) u
  have hQ : ((3141593 * 1048576 * 50 ^ u : Nat) : Rat) ≤
      ((1000000 * cNat * qNum ^ 2 * 37 ^ u : Nat) : Rat) := by
    exact_mod_cast hcheck
  push_cast at hQ
  have hmul : (3141593 / 1000000 : Rat) * 50 ^ u * (1000000 * 1048576) ≤
      ((qNum : Rat) / 1024) ^ 2 * (cNat : Rat) * 37 ^ u * (1000000 * 1048576) := by
    linarith
  nlinarith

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
    (hβ2 : 2 ≤ cfg.beta) (hβ44 : cfg.beta ≤ 44)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hW : exactCyclesUpper cfg ch.nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBound gammaBarRatBlich (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 544) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch hβ2 (by omega) htours1 htours_lt
    ((bkzTotalCyclesCapOf_le_exact cfg ch.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich hkn hβ44 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

/-! ## Section 2: Chernoff–Gaussian Spec for `β = 43` (`c = 17`) -/

private def q17Num : Nat → Nat
  | 0 => 441 | 1 => 512 | 2 => 595 | 3 => 692 | 4 => 804 | 5 => 935 | 6 => 1087 | 7 => 1263
  | 8 => 1468 | 9 => 1707 | 10 => 1984 | 11 => 2307 | 12 => 2681 | 13 => 3117 | 14 => 3623
  | 15 => 4212 | 16 => 4896 | 17 => 5691 | 18 => 6616 | 19 => 7691 | 20 => 8940 | 21 => 10393
  | 22 => 12081 | 23 => 14044 | 24 => 16326 | 25 => 18979 | 26 => 22062 | 27 => 25647
  | 28 => 29814 | 29 => 34657 | 30 => 40288 | 31 => 46834 | 32 => 54444 | 33 => 63289
  | 34 => 73572 | 35 => 85526 | 36 => 99422 | 37 => 115575 | 38 => 134354 | 39 => 156183
  | 40 => 181559 | 41 => 211058 | 42 => 245350 | _ => 0

private def q17Check (u : Nat) : Bool :=
  decide (3141593 * 1048576 * 50 ^ u ≤ 1000000 * 17 * (q17Num u) ^ 2 * 37 ^ u)

private theorem q17Check_all : (List.range 43).all q17Check = true := by decide

private theorem q17_spec (u : Nat) (hu : u < 43) :
    Real.sqrt (Real.pi / ((17 : Rat) : ℝ) * (((50 : ℝ) / 37) ^ u)) ≤
      (((q17Num u : Rat) / 1024 : Rat) : ℝ) := by
  have hmem : u ∈ List.range 43 := List.mem_range.mpr hu
  have hchk : q17Check u = true := List.all_eq_true.mp q17Check_all u hmem
  exact sqrt_pi_div_nat_alpha_le (cNat := 17) (by decide) (of_decide_eq_true hchk)

private def fZ17 (u : Nat) : Rat := 1 + (q17Num u : Rat) / 1024
private def fP17 (u : Nat) : Rat := (q17Num u : Rat) / 2048

private theorem exp17_le : Real.exp ((17 : Rat) : ℝ) ≤ ((24154953 : Rat) : ℝ) := by
  simpa using exp_nat_le 17 24154953 (by norm_num)

private def chernoffHNat (q : Nat → Nat) : Nat → Nat
  | 0 => 1024
  | 1 => 1024
  | u + 2 => 1024 + ((1024 + q (u + 1)) * chernoffHNat q (u + 1) + 1023) / 1024

private def chernoffSNat (q : Nat → Nat) : Nat → Nat
  | 0 => 2048
  | u + 1 => 2048 + chernoffSNat q u + (q (u + 1) * chernoffHNat q (u + 1) + 1023) / 1024

private theorem chernoffH_le_nat (q : Nat → Nat) :
    ∀ u, chernoffH (fun k => 1 + (q k : Rat) / 1024) u ≤ (chernoffHNat q u : Rat) / 1024
  | 0 => by simp [chernoffH, chernoffHNat]
  | 1 => by simp [chernoffH, chernoffHNat]
  | u + 2 => by
    unfold chernoffH chernoffHNat
    have ih := chernoffH_le_nat q (u + 1)
    have hmul : (1 + (q (u + 1) : Rat) / 1024) *
        chernoffH (fun k => 1 + (q k : Rat) / 1024) (u + 1) ≤
        (1 + (q (u + 1) : Rat) / 1024) * ((chernoffHNat q (u + 1) : Rat) / 1024) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hdiv : (1024 + q (u + 1)) * chernoffHNat q (u + 1) ≤
        1024 * (((1024 + q (u + 1)) * chernoffHNat q (u + 1) + 1023) / 1024) := by
      omega
    have hdivQ : (((1024 + q (u + 1)) * chernoffHNat q (u + 1) : Nat) : Rat) ≤
        ((1024 * (((1024 + q (u + 1)) * chernoffHNat q (u + 1) + 1023) / 1024) : Nat) : Rat) := by
      exact_mod_cast hdiv
    push_cast at hdivQ ⊢
    linarith

private theorem chernoffS_le_nat (q : Nat → Nat) :
    ∀ u, chernoffS (fun k => 1 + (q k : Rat) / 1024) (fun k => (q k : Rat) / 2048) u ≤
      (chernoffSNat q u : Rat) / 2048
  | 0 => by simp [chernoffS, chernoffSNat]
  | u + 1 => by
    unfold chernoffS chernoffSNat
    have ihS := chernoffS_le_nat q u
    have ihH := chernoffH_le_nat q (u + 1)
    have hmul : ((q (u + 1) : Rat) / 2048) *
        chernoffH (fun k => 1 + (q k : Rat) / 1024) (u + 1) ≤
        ((q (u + 1) : Rat) / 2048) * ((chernoffHNat q (u + 1) : Rat) / 1024) :=
      mul_le_mul_of_nonneg_left ihH (by positivity)
    have hdiv : q (u + 1) * chernoffHNat q (u + 1) ≤
        1024 * ((q (u + 1) * chernoffHNat q (u + 1) + 1023) / 1024) := by
      omega
    have hdivQ : ((q (u + 1) * chernoffHNat q (u + 1) : Nat) : Rat) ≤
        ((1024 * ((q (u + 1) * chernoffHNat q (u + 1) + 1023) / 1024) : Nat) : Rat) := by
      exact_mod_cast hdiv
    push_cast at hdivQ ⊢
    linarith

private theorem chernoffS_17_42_le :
    (24154953 : Rat) * chernoffS fZ17 fP17 42 ≤
      (33186089790316888725237520273243579659682250008380757046 : Rat) := by
  have hS : chernoffS fZ17 fP17 42 ≤ (chernoffSNat q17Num 42 : Rat) / 2048 :=
    chernoffS_le_nat q17Num 42
  have hNat : 24154953 * chernoffSNat q17Num 42 ≤
      2048 * 33186089790316888725237520273243579659682250008380757046 := by
    decide
  have hNatQ : ((24154953 * chernoffSNat q17Num 42 : Nat) : Rat) ≤
      ((2048 * 33186089790316888725237520273243579659682250008380757046 : Nat) : Rat) := by
    exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_43 : ChernoffSpec 43 where
  c := 17
  hc_pos := by decide
  fZ := fZ17
  fP := fP17
  hfZ_nn := fun u => by unfold fZ17; positivity
  hfP_nn := fun u => by unfold fP17; positivity
  hfZ := fun u hu => by
    have h := q17_spec u hu
    unfold fZ17
    push_cast at h ⊢
    linarith
  hfP := fun u hu => by
    have h := q17_spec u hu
    unfold fP17
    push_cast at h ⊢
    linarith
  nodeUB := 33186089790316888725237520273243579659682250008380757046
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ17 fP17 42 : ℝ) := by
      have h1 := chernoffS_ge_one fZ17 fP17 (fun u => by unfold fZ17; positivity)
        (fun u => by unfold fP17; positivity) 42
      have h1R : (1 : ℝ) ≤ (chernoffS fZ17 fP17 42 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((17 : Rat) : ℝ) * (chernoffS fZ17 fP17 42 : ℝ) ≤
        ((24154953 : Rat) : ℝ) * (chernoffS fZ17 fP17 42 : ℝ) :=
      mul_le_mul_of_nonneg_right exp17_le hSnn
    have hrat : ((24154953 : Rat) : ℝ) * (chernoffS fZ17 fP17 42 : ℝ) ≤
        ((33186089790316888725237520273243579659682250008380757046 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_17_42_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat

/-! ## Section 3: `dim-1024` Deterministic Primal BKZ-43 (`T = 74904`, Blichfeldt 1914) -/

def cfg_dim1024_b43_t74904 : BkzConfig := ⟨1024, 43, 74904⟩
def cycleBound_dim1024_b43_t74904 : Nat :=
  12021935321623062392206986714229962522041581215226750303951022967211061770331
def spaceBound_dim1024_b43_t74904 : Nat := 2386118434568

private theorem postInsert_dim1024_b43 :
    postInsertBoundCheck99 1024 1024 43 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim1024_b43_t74904 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_dim1024_b43_t74904)
      cycleBound_dim1024_b43_t74904 spaceBound_dim1024_b43_t74904 8361030641 1 :=
  mkTargetCertBlich chernoffSpec_43
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim1024_b43_t74904 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_dim1024_b43_t74904 spaceBound_dim1024_b43_t74904 8361030641 1
      (by decide) (by decide) (by unfold cfg_dim1024_b43_t74904 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_43; decide)
    target_blich_dim1024_beta43
    postInsert_dim1024_b43

#print axioms cert_blich_dim1024_b43_t74904

end HermiteSVP.Bkz.Targets
