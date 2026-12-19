import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt

/-!
# Parametric Target Library for `dim-1024` (`entryBits = 544`, native `δ = 99/100`)

Instantiates `RiscvPrefixCertificate` for `dim-1024` Deterministic Primal BKZ-36
(`T = 89880`, Blichfeldt 1914 bound, `γ = 101667669017 / 1`) on top of
`BkzCoroutineExecution`, with:
- Exact tight per-`β` node upper bounds `maxEnumNodes (50/37) 36` and exact tight
  closed-form `cycleBound` (`W ≈ 3.951 × 10^73 < 2^256`) and 64-bit-aligned
  `spaceBound` (`S = 2383565682688 < 2^60`).
- Native `< 2^544` post-insertion entry bound via `postInsertBoundCheck99 1024 1024 36 (2^544) = true`.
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
open HermiteSVP.Bkz.CoroutineExecution

/-! ## Section 1: Exact Tight `maxEnumNodes (50/37) β` Bounds & Closed-Form Cycle/Space Helpers -/

private theorem levelBranchBound_le_of_lt_sq {α : Rat} {u a b k : Nat}
    (ha : α.num.toNat = a) (hb : α.den = b)
    (hlt_mul : 4 * a ^ u < (k + 1) ^ 2 * b ^ u) :
    levelBranchBound α u ≤ k + 1 := by
  unfold levelBranchBound
  rw [ha, hb]
  have hlt : 4 * a ^ u / b ^ u < (k + 1) * (k + 1) := by
    by_cases h0 : b ^ u = 0
    · rw [h0] at hlt_mul; omega
    · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h0)).mpr (by simpa [pow_two] using hlt_mul)
  have hsq : Nat.sqrt (4 * a ^ u / b ^ u) < k + 1 := Nat.sqrt_lt.mpr hlt
  omega

private def maxEnumNodesUpper (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | u + 1 => 1 + f u * maxEnumNodesUpper f u

private theorem maxEnumNodes_le_upper (α : Rat) (f : Nat → Nat) (s : Nat)
    (hf : ∀ u < s, levelBranchBound α u ≤ f u) :
    maxEnumNodes α s ≤ maxEnumNodesUpper f s := by
  induction s with
  | zero => exact le_rfl
  | succ u ih =>
    rw [show maxEnumNodes α (u + 1) = 1 + levelBranchBound α u * maxEnumNodes α u from rfl,
      show maxEnumNodesUpper f (u + 1) = 1 + f u * maxEnumNodesUpper f u from rfl]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul (hf u (Nat.lt_succ_self u)) (ih fun v hv => hf v (Nat.lt_trans hv (Nat.lt_succ_self u)))) 1

private theorem alpha99_num : (((50 / 37 : Rat)).num).toNat = 50 := by norm_num
private theorem alpha99_den : ((50 / 37 : Rat)).den = 37 := by norm_num

private def branchUpper99 : Nat → Nat
  | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 4 | 5 => 5 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 8
  | 10 => 10 | 11 => 11 | 12 => 13 | 13 => 15 | 14 => 17 | 15 => 20 | 16 => 23 | 17 => 26
  | 18 => 31 | 19 => 35 | 20 => 41 | 21 => 48 | 22 => 55 | 23 => 64 | 24 => 75 | 25 => 87
  | 26 => 101 | 27 => 117 | 28 => 136 | 29 => 158 | 30 => 184 | 31 => 213 | 32 => 248
  | 33 => 288 | 34 => 335 | 35 => 389 | 36 => 452 | 37 => 526 | 38 => 611 | _ => 0

private theorem levelBranchBound_99_le (u : Nat) (hu : u < 39) :
    levelBranchBound (50 / 37) u ≤ branchUpper99 u := by
  interval_cases u <;>
    exact levelBranchBound_le_of_lt_sq alpha99_num alpha99_den (by norm_num [branchUpper99])

private theorem maxEnumNodes_99_le (s : Nat) (hs : s ≤ 39) :
    maxEnumNodes (50 / 37) s ≤ maxEnumNodesUpper branchUpper99 s :=
  maxEnumNodes_le_upper (50 / 37) branchUpper99 s (fun u hu => levelBranchBound_99_le u (by omega))

/-- Exact tight node upper bound for `maxEnumNodes (50/37) 36`. -/
theorem maxEnumNodes_99_36 :
    maxEnumNodes (50 / 37) 36 ≤ 107381738096798251775861362393163986298952339311161585 :=
  (maxEnumNodes_99_le 36 (by omega)).trans (by decide)

/-- Exact tight node upper bound for `maxEnumNodes (50/37) 37`. -/
theorem maxEnumNodes_99_37 :
    maxEnumNodes (50 / 37) 37 ≤ 48536545619752809802689335801710121807126457368645036421 :=
  (maxEnumNodes_99_le 37 (by omega)).trans (by decide)

/-- Exact closed-form cycle upper bound using `CellRiscv64.final_room`
(`coreBudget ≤ 805782724422417952356658250755`) and a proven `nodeUB ≥ maxEnumNodes (50/37) cfg.beta`. -/
def exactCyclesUpper (cfg : BkzConfig) (nodeUB : Nat) : Nat :=
  let coreHi := 805782724422417952356658250755
  let enumB := blk03CyclesBound cfg + blk04CyclesBound cfg + 3 * enumNodeCycles cfg * nodeUB + 64
  let posStep := enumB + insertCyclesCap cfg + coreHi + 64
  let tourB := (cfg.maxDim - 1) * posStep + 20
  coreHi + 38 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCap_le_exact (cfg : BkzConfig) (nodeUB : Nat)
    (hnodes : maxEnumNodes (50 / 37) cfg.beta ≤ nodeUB) :
    bkzTotalCyclesCap cfg ≤ exactCyclesUpper cfg nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 805782724422417952356658250755 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  unfold bkzTotalCyclesCap tourCap posStepCap enumCyclesBound exactCyclesUpper
  dsimp only
  generalize CellRiscv64.coreBudget = cb at hcore ⊢
  have h1 : 3 * enumNodeCycles cfg * maxEnumNodes (50 / 37) cfg.beta ≤
      3 * enumNodeCycles cfg * nodeUB :=
    Nat.mul_le_mul_left _ hnodes
  have h2 :
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * maxEnumNodes (50 / 37) cfg.beta + 64 +
        insertCyclesCap cfg + cb + 64 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + 805782724422417952356658250755 + 64 := by
    omega
  have h3 := Nat.mul_le_mul_left (cfg.maxDim - 1) h2
  have h4 := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right h3 20)
  omega

private theorem mkSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 1024) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (21592 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem mkTargetCertBlich {maxDim cycleBound spaceBound gammaNum gammaDen nodeUB : Nat}
    {cfg : BkzConfig}
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ39 : cfg.beta ≤ 39)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hnodes : maxEnumNodes (50 / 37) cfg.beta ≤ nodeUB)
    (hW : exactCyclesUpper cfg nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBound gammaBarRatBlich (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 544) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs hβ2 hβ39 htours1 htours_lt
    ((bkzTotalCyclesCap_le_exact cfg nodeUB hnodes).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich hkn hβ39 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

/-! ## Section 2: `dim-1024` Deterministic Primal BKZ-36 (`T = 89880`, Blichfeldt 1914) -/

def cfg_dim1024_b36_t89880 : BkzConfig := ⟨1024, 36, 89880⟩
def cycleBound_dim1024_b36_t89880 : Nat :=
  39507579710044387056243676922923931669865315550464919816857627253387065635
def spaceBound_dim1024_b36_t89880 : Nat := 2383565682688

private theorem postInsert_dim1024_b36 :
    postInsertBoundCheck99 1024 1024 36 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim1024_b36_t89880 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_dim1024_b36_t89880)
      cycleBound_dim1024_b36_t89880 spaceBound_dim1024_b36_t89880 101667669017 1 :=
  mkTargetCertBlich (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim1024_b36_t89880 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_dim1024_b36_t89880 spaceBound_dim1024_b36_t89880 101667669017 1
      (by decide) (by decide) (by unfold cfg_dim1024_b36_t89880 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_36 (by decide)
    target_blich_dim1024_beta36
    postInsert_dim1024_b36

#print axioms cert_blich_dim1024_b36_t89880

/-! ## Section 3: `dim-1024` Deterministic Primal BKZ-37 (`T = 87384`, Blichfeldt 1914) -/

def cfg_dim1024_b37_t87384 : BkzConfig := ⟨1024, 37, 87384⟩
def cycleBound_dim1024_b37_t87384 : Nat :=
  17811628557513678795533028488223869645250287870729826177701297363580579277595
def spaceBound_dim1024_b37_t87384 : Nat := 2383903376320

private theorem postInsert_dim1024_b37 :
    postInsertBoundCheck99 1024 1024 37 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim1024_b37_t87384 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_dim1024_b37_t87384)
      cycleBound_dim1024_b37_t87384 spaceBound_dim1024_b37_t87384 68309276178 1 :=
  mkTargetCertBlich (nodeUB := 48536545619752809802689335801710121807126457368645036421)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim1024_b37_t87384 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_dim1024_b37_t87384 spaceBound_dim1024_b37_t87384 68309276178 1
      (by decide) (by decide) (by unfold cfg_dim1024_b37_t87384 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_37 (by decide)
    target_blich_dim1024_beta37
    postInsert_dim1024_b37

#print axioms cert_blich_dim1024_b37_t87384

/-! ## Section 4: Wave-5B Widened `entryBits = 544` BKZ-37 Certificates (`dim-512, 640, 768, 896`) -/

def cfg_dim512_b37_t21852 : BkzConfig := ⟨512, 37, 21852⟩
def cycleBound_dim512_b37_t21852 : Nat :=
  556428926929334290721003574882770608487279401231562588781431561907067385267
def spaceBound_dim512_b37_t21852 : Nat := 2380415143680

private theorem postInsert_dim512_b37 :
    postInsertBoundCheck99 512 512 37 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 512 = 144 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim512_b37_t21852 :
    RiscvPrefixCertificate 512 (bkzImage cfg_dim512_b37_t21852)
      cycleBound_dim512_b37_t21852 spaceBound_dim512_b37_t21852 259638 1 :=
  mkTargetCertBlich (nodeUB := 48536545619752809802689335801710121807126457368645036421)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim512_b37_t21852 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 512 cfg_dim512_b37_t21852 spaceBound_dim512_b37_t21852 259638 1
      (by decide) (by decide) (by unfold cfg_dim512_b37_t21852 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_37 (by decide)
    target_blich_dim512_beta37
    postInsert_dim512_b37

def cfg_dim640_b37_t34140 : BkzConfig := ⟨640, 37, 34140⟩
def cycleBound_dim640_b37_t34140 : Nat :=
  1698311707291547043648010096441308918755211333271616964490954628430393803315
def spaceBound_dim640_b37_t34140 : Nat := 2381244902656

private theorem postInsert_dim640_b37 :
    postInsertBoundCheck99 640 640 37 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 640 = 176 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim640_b37_t34140 :
    RiscvPrefixCertificate 640 (bkzImage cfg_dim640_b37_t34140)
      cycleBound_dim640_b37_t34140 spaceBound_dim640_b37_t34140 5876678 1 :=
  mkTargetCertBlich (nodeUB := 48536545619752809802689335801710121807126457368645036421)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim640_b37_t34140 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 640 cfg_dim640_b37_t34140 spaceBound_dim640_b37_t34140 5876678 1
      (by decide) (by decide) (by unfold cfg_dim640_b37_t34140 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_37 (by decide)
    target_blich_dim640_beta37
    postInsert_dim640_b37

def cfg_dim768_b37_t49152 : BkzConfig := ⟨768, 37, 49152⟩
def cycleBound_dim768_b37_t49152 : Nat :=
  4225800647521159172424242834894135014910074108028439637916731269201030813707
def spaceBound_dim768_b37_t49152 : Nat := 2382118669056

private theorem postInsert_dim768_b37 :
    postInsertBoundCheck99 768 768 37 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 768 = 208 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim768_b37_t49152 :
    RiscvPrefixCertificate 768 (bkzImage cfg_dim768_b37_t49152)
      cycleBound_dim768_b37_t49152 spaceBound_dim768_b37_t49152 133088877 1 :=
  mkTargetCertBlich (nodeUB := 48536545619752809802689335801710121807126457368645036421)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim768_b37_t49152 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 768 cfg_dim768_b37_t49152 spaceBound_dim768_b37_t49152 133088877 1
      (by decide) (by decide) (by unfold cfg_dim768_b37_t49152 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_37 (by decide)
    target_blich_dim768_beta37
    postInsert_dim768_b37

def cfg_dim896_b37_t66912 : BkzConfig := ⟨896, 37, 66912⟩
def cycleBound_dim896_b37_t66912 : Nat :=
  9136130721615472606125717723417094335871631101836473635495443860392010117195
def spaceBound_dim896_b37_t66912 : Nat := 2382974667008

private theorem postInsert_dim896_b37 :
    postInsertBoundCheck99 896 896 37 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 896 = 240 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim896_b37_t66912 :
    RiscvPrefixCertificate 896 (bkzImage cfg_dim896_b37_t66912)
      cycleBound_dim896_b37_t66912 spaceBound_dim896_b37_t66912 3016220852 1 :=
  mkTargetCertBlich (nodeUB := 48536545619752809802689335801710121807126457368645036421)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim896_b37_t66912 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 896 cfg_dim896_b37_t66912 spaceBound_dim896_b37_t66912 3016220852 1
      (by decide) (by decide) (by unfold cfg_dim896_b37_t66912 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_37 (by decide)
    target_blich_dim896_beta37
    postInsert_dim896_b37

#print axioms cert_blich_dim512_b37_t21852
#print axioms cert_blich_dim640_b37_t34140
#print axioms cert_blich_dim768_b37_t49152
#print axioms cert_blich_dim896_b37_t66912

end HermiteSVP.Bkz.Targets
