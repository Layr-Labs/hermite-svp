import Submission.Tower.FullProgramProbBridgeHelpers

/-!
# Good-Trial Construction & Single-Trial Miss Probability Bound (`FullProgramProbBridge`)

Connects `GoodPsi`, `GoodAlphas`, `Step1OutcomeValid`, `PrimeTrialSpec`, and `TowerTrialProb`
to prove the master single-trial miss probability bound **`oneTrialModel_miss_le_spec`**:

1. **`good_ready_towerRun_miss_le`**: Instantiates `GoodTowerData cfg sb isShort` on any
   `(GoodPsi, GoodAlphas, .ready)` branch and applies `goodTowerData_miss_le_core` to prove
   `Pr[towerRunModel ... ≠ 1] ≤ ENNReal.ofReal (Real.exp (-E1000/1000) + u100k/100000)`.
2. **`oneTrialModel_miss_le_spec`**: Applies `prEvent_cond_good_le` twice (`drawPsiCoords` then
   `drawFlagPairs`), `good_ready_towerRun_miss_le`, and `S.hpm_bound` to conclude
   `Pr{let r ← oneTrialModel ... (B_one + 5)}[r.1 ≠ 1] ≤ ENNReal.ofReal ((S.pm100k : ℝ) / 100000)`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators ENNReal Matrix
open OracleComp MeasureTheory ProbabilityTheory SampleableType Real
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open Submission.Common Submission.Babai Submission.Klein
open Submission.Math.ProthPrimes Submission.Math.SuperlatticeStep1
open Submission.Math.FlagHom (InvMod2Matrix cycleSublattice dualSubspace)
open Submission.Math.GaussianPoisson
open Submission.Math.TowerDistortion Submission.Math.ChebyshevCap Submission.Math.KleinND

-- =====================================================================
-- Section 1: Good-Trial Conditional Bound (`good_ready_towerRun_miss_le`)
-- =====================================================================

/-- **Master Good-Trial Conditional Bound (`good_ready_towerRun_miss_le`):**
Given a `.ready` Step-1 outcome satisfying `Step1OutcomeValid`, `GoodPsi`, `GoodAlphas`, and
`S : PrimeTrialSpec m (normGS B_act H.hmk)`, constructs `GoodTowerData cfg sb isShort` and
proves the exact conditional `towerRunModel` miss probability bound
`≤ ENNReal.ofReal (Real.exp (-((S.E1000 : ℝ) / 1000)) + (S.u100k : ℝ) / 100000)`! -/
theorem good_ready_towerRun_miss_le {p k m detSqFp32 : Nat}
    {image : Image} {B : TrialLoopBases} {basis : Basis k}
    {C : Step0Step1Contract p k image B basis}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ}
    (H : Step0MathData k m detSqFp32 basis B_act D_s0 η_s0)
    (hCV : ContractTowerValid C m detSqFp32)
    (S : PrimeTrialSpec m (normGS B_act H.hmk))
    {xs : List Nat}
    {M_b : Fin m → Fin m → Int} {D_b : Fin m → Nat} {dShift : Nat}
    {M_k : Nat → Nat → Int} {P_k : Nat → KleinCoordParam} {isShort : (Fin m → Int) → Bool}
    (hReady :
      let dp := dimParams m
      let s0Fp32 := if S.isHeavy then dp.s0HeavyFp32 else if S.isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
      C.step1Outcome m S.isHeavy S.pIdx s0Fp32 xs = .ready M_b D_b dShift M_k P_k isShort)
    (hStep1 :
      let dp := dimParams m
      let s0Fp32 := if S.isHeavy then dp.s0HeavyFp32 else if S.isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
      Step1OutcomeValid (detSqFp32 := detSqFp32) H.hmk B_act S.isHeavy S.pIdx s0Fp32 xs
        (.ready M_b D_b dShift M_k P_k isShort))
    {t_psi : ℝ}
    (ht_psi :
      let dp := dimParams m
      let s0Fp32 := if S.isHeavy then dp.s0HeavyFp32 else if S.isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
      let chiNum := if S.isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
      t_psi = (Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32)) / ((chiNum : ℝ) / 1000))
    (hGpsi : GoodPsi H.hmk B_act (prothPrimeTable.getD S.pIdx ⟨1, 6, 3⟩).val t_psi ((S.e0_e9 : ℝ) / (FP_SCALE : ℝ)) xs)
    {ps : List (BitVec 64 × BitVec 64)}
    (hpsLen : ps.length = if S.isHeavy then 3 else 2)
    (hGA_exists :
      let e := prothPrimeTable.getD S.pIdx ⟨1, 6, 3⟩
      let chiNum := if S.isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
      let hm65 : m ≤ 65 := le_trans H.hmk H.hk65
      ∃ (U : Matrix (Fin m) (Fin m) ℤ) (hKlein : KleinNDParamValid m M_k P_k),
        |U.det| = 1 ∧
        let B_sup : Matrix (Fin m) (Fin m) ℝ :=
          ((1 : ℝ) / (e.val : ℝ)) • (normGS B_act H.hmk * ((superBasisMat m e.val xs * Uᵀ).map Int.cast))
        let s0_real : ℝ := hKlein.s_top / (8 * Real.sqrt 2)
        let t_real : ℝ := s0_real / ((chiNum : ℝ) / 1000)
        GoodAlphas H.hm40 hm65 S.isHeavy B_sup t_real chiNum S.e0_e9 S.d2_e9 ps ∧
        (∀ w : Fin m → ℤ, gsNorm hKlein.r hKlein.mu w ^ 2 = vecSqNorm (B_sup.mulVec (liftZ w))) ∧
        (let dp := dimParams m
         let s0Fp32 := if S.isHeavy then dp.s0HeavyFp32 else if S.isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
         Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ≤ s0_real ∧
         s0_real ≤ Real.sqrt (1001 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32)) ∧
        (let sp := Nat.log2 e.val - 3
         let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
         let dp := dimParams m
         let s0Fp32 := if S.isHeavy then dp.s0HeavyFp32 else if S.isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
         let sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
         ∀ l, 1 ≤ l → l ≤ towerLevels S.isHeavy →
           let d := towerLevelDesc m S.isHeavy l
           let csSq := levelCsSqModel sTopSq dShift (towerLevels S.isHeavy) (towerTopShift S.isHeavy) l d.shift
           let s_l := Real.sqrt 2 ^ l * s0_real
           ∀ v : Fin m → ℤ,
             vecSqNorm (B_sup.mulVec (liftZ v)) ≤
               ((18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ))) ^ 2 →
             (∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60 ∧
             ∃ pk : (initParams M_b D_b csSq).PackedVec,
               (initParams M_b D_b csSq).encode v = some pk ∧
               (initParams M_b D_b csSq).decodeFast pk = some v ∧
               (initParams M_b D_b csSq).decodeCanonical pk = some v) ∧
        (∀ w z : Fin m → ℤ, z ≠ 0 →
          B_sup.mulVec (liftZ w) = (normGS B_act H.hmk).mulVec (liftZ z) →
          vecSqNorm ((normGS B_act H.hmk).mulVec (liftZ z)) ≤
            (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2 →
          isShort w = true)) :
    let dp := dimParams m
    let s0Fp32 := if S.isHeavy then dp.s0HeavyFp32 else if S.isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
    let e := prothPrimeTable.getD S.pIdx ⟨1, 6, 3⟩
    let sp := Nat.log2 e.val - 3
    let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
    let sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
    let sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
    let alphas : Fin 3 → Nat := fun c => (ps.map (flagPairAlpha m)).getD c.val 0
    let babai : Nat → Babai2MParams m := fun l =>
      let d := towerLevelDesc m S.isHeavy l
      initParams M_b D_b (levelCsSqModel sTopSq dShift (towerLevels S.isHeavy) (towerTopShift S.isHeavy) l d.shift)
    let sched := phaseN1Schedule m S.isHeavy S.isScaleA S.pIdx
    let cfg := mkTowerConfig m k S.isHeavy sb sched.1 sched.2 alphas babai M_k P_k
    let B_one := chebTickBudget (m * maxTowerRunKleinCalls m S.isHeavy sched.1 sched.2)
    let hm1 : 1 ≤ cfg.m := Nat.le_trans (by decide : 1 ≤ 40) H.hm40
    Pr{let r ← towerRunModel cfg hm1 isShort (TowerArenaState.empty cfg.m) (B_one + 5)}[r.1 ≠ 1] ≤
      ENNReal.ofReal (Real.exp (-((S.E1000 : ℝ) / 1000)) + (S.u100k : ℝ) / 100000) := by
  intro dp s0Fp32 e sp pFp32 sTopSq sb alphas babai sched cfg B_one hm1
  have hm40 : 40 ≤ m := H.hm40
  have hm65 : m ≤ 65 := le_trans H.hmk H.hk65
  have hm1' : 1 ≤ m := by omega
  obtain ⟨U, hKlein, hU, hGA, hgsNorm, hs0_bds, hbabai_enc, hshort⟩ := hGA_exists
  let B_norm := normGS B_act H.hmk
  set B_sup : Matrix (Fin m) (Fin m) ℝ :=
    ((1 : ℝ) / (e.val : ℝ)) • (B_norm * ((superBasisMat m e.val xs * Uᵀ).map Int.cast))
  set s0_real : ℝ := hKlein.s_top / (8 * Real.sqrt 2)
  set chiNum : Nat := if S.isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
  set t_real : ℝ := s0_real / ((chiNum : ℝ) / 1000)
  have hpr := dimParams_prime_ranges ⟨m - 40, by omega⟩
  have hs0B := dimParams_s0_bounds ⟨m - 40, by omega⟩
  have hs0G := dimParams_s0_ge_light ⟨m - 40, by omega⟩
  have hpb := phaseN1_bounds hm40 hm65
  have hd12 := levelDesc12_facts_all ⟨m - 40, by omega⟩ S.isHeavy
  simp only [show 40 + (m - 40) = m by omega] at hpr hs0B hs0G hpb hd12
  have hpIdx_jMax : S.pIdx < dp.jMax := by
    change S.pIdx < (dimParams m).jMax
    rcases S.hactive with ⟨_, _, _, _, hlt⟩ | ⟨_, _, hlt⟩ | ⟨_, _, _, hlt⟩
    · exact lt_of_lt_of_le hlt (by omega)
    · exact lt_of_lt_of_le hlt (by omega)
    · exact hlt
  have hpIdx144 : S.pIdx < 144 := lt_of_lt_of_le hpIdx_jMax hpr.2.2.1
  have hpMode : S.isHeavy = false → S.pIdx < 18 := fun hF => by
    rcases S.hactive with ⟨_, _, _, _, hlt⟩ | ⟨_, _, hlt⟩ | ⟨hT, _, _, _⟩
    · omega
    · omega
    · rw [hT] at hF; cases hF
  have hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32 := by
    rcases S.hactive with ⟨hF, hT, h2s, _, _⟩ | ⟨hF, hF2, _⟩ | ⟨hT, _, _, _⟩
    · dsimp only [s0Fp32]; rw [hF, hT]; exact hs0G.2 h2s
    · dsimp only [s0Fp32]; rw [hF, hF2]; exact le_rfl
    · dsimp only [s0Fp32]; rw [hT]; exact hs0G.1
  have hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28 := by
    rcases S.hactive with ⟨hF, hT, h2s, _, _⟩ | ⟨hF, hF2, _⟩ | ⟨hT, _, _, _⟩
    · dsimp only [s0Fp32]; rw [hF, hT]; exact (hs0B.2.2.2.2 h2s).2
    · dsimp only [s0Fp32]; rw [hF, hF2]; exact hs0B.2.1
    · dsimp only [s0Fp32]; rw [hT]; exact hs0B.2.2.2.1
  have hschedB : sched.1 < 2 ^ 63 ∧ sched.2 < 2 ^ 63 ∧
      10 ^ 14 ≤ m * maxTowerRunKleinCalls m S.isHeavy sched.1 sched.2 := by
    rcases S.hactive with ⟨hF, hT, h2s, h7, hlt⟩ | ⟨hF, hF2, hlt⟩ | ⟨hT, hF2, hge, hlt⟩
    · dsimp only [sched]; rw [hF, hT]; exact hpb.1 h2s S.pIdx h7 hlt
    · dsimp only [sched]; rw [hF, hF2]; exact hpb.2.1 S.pIdx hlt
    · dsimp only [sched]; rw [hT, hF2]; exact hpb.2.2 S.pIdx hlt hge
  have hN1_eq : cfg.n1Outer * cfg.n1Inner = opt5CN1Total m S.isHeavy S.isScaleA S.pIdx := by
    change sched.1 * sched.2 = opt5CN1Total m S.isHeavy S.isScaleA S.pIdx
    dsimp only [sched]; unfold phaseN1Schedule opt5CN1Total
    cases S.isHeavy
    · cases S.isScaleA <;> rfl
    · simp only [↓reduceIte, one_mul]
  have hN1_pos : 1 ≤ cfg.n1Outer * cfg.n1Inner := by
    rw [hN1_eq]
    rcases S.hactive with ⟨hF, hT, h2s, h7, hlt⟩ | ⟨hF, hF2, hlt⟩ | ⟨hT, hF2, _, _⟩
    · have hlt18 : S.pIdx < 18 := lt_of_lt_of_le hlt hpr.2.2.2
      have h := opt5CN1Total_pos_all ⟨m - 40, by omega⟩ false true ⟨S.pIdx, hlt18⟩
        (fun _ => by
          simp only [show 40 + (m - 40) = m by omega, show dimParams m = dp from rfl]
          exact ⟨h2s, h7, hlt⟩)
      simpa only [show 40 + (m - 40) = m by omega, hF, hT] using h
    · have hlt18 : S.pIdx < 18 := by omega
      have h := opt5CN1Total_pos_all ⟨m - 40, by omega⟩ false false ⟨S.pIdx, hlt18⟩ (fun h => by cases h)
      simpa only [show 40 + (m - 40) = m by omega, hF, hF2] using h
    · have h := opt5CN1Total_pos_all ⟨m - 40, by omega⟩ true false ⟨0, by decide⟩ (fun h => by cases h)
      simpa only [show 40 + (m - 40) = m by omega, hT, hF2, opt5CN1Total, ↓reduceIte] using h
  have hN1_le_max : cfg.n1Outer * cfg.n1Inner ≤ opt5CMaxN1 m S.isHeavy := by
    rw [hN1_eq]
    rcases S.hactive with ⟨hF, hT, h2s, _, hlt⟩ | ⟨hF, hF2, hlt⟩ | ⟨hT, hF2, _, _⟩
    · have hlt18 : S.pIdx < 18 := lt_of_lt_of_le hlt hpr.2.2.2
      have h := opt5CN1Total_le_max_all ⟨m - 40, by omega⟩ false true ⟨S.pIdx, hlt18⟩
        (fun _ => by simpa only [show 40 + (m - 40) = m by omega] using h2s)
      simpa only [show 40 + (m - 40) = m by omega, hF, hT] using h
    · have hlt18 : S.pIdx < 18 := by omega
      have h := opt5CN1Total_le_max_all ⟨m - 40, by omega⟩ false false ⟨S.pIdx, hlt18⟩ (fun h => by cases h)
      simpa only [show 40 + (m - 40) = m by omega, hF, hF2] using h
    · have h := opt5CN1Total_le_max_all ⟨m - 40, by omega⟩ true false ⟨0, by decide⟩ (fun h => by cases h)
      simpa only [show 40 + (m - 40) = m by omega, hT, hF2, opt5CN1Total, ↓reduceIte] using h
  have hAlpha : ∀ c : Fin 3, c.val < (if S.isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m :=
    fun c hc => hGA.1 c.val hc
  have hNz : ∀ c, c < (if S.isHeavy then 3 else 2) → (ps.map (flagPairAlpha m)).getD c 0 ≠ 0 :=
    fun c hc => (hGA.1 c hc).1.ne'
  have hValid : cfg.Valid sb :=
    ready_cfg_valid hCV hpIdx144 hpMode hs0Lo hs0Hi H.hdet_lo H.hdet_hi hschedB.1 hschedB.2.1 hReady hpsLen hNz
  have hpv_ge257 : 257 ≤ e.val := by
    have h := prothPrime_active_bounds ⟨m - 40, by omega⟩ ⟨S.pIdx, hpIdx144⟩
    simpa only [show 40 + (m - 40) = m by omega] using h.1
  have hpv_pos : 0 < e.val := by omega
  have hpvR_pos : (0 : ℝ) < (e.val : ℝ) := by exact_mod_cast hpv_pos
  have hdet1 : |B_norm.det| = 1 := normGS_abs_det_eq_one hm1' H.hmk H.hB_det
  have hdetS : B_sup.det ≠ 0 := B_sup_det_ne_zero hm1' hpv_pos xs B_norm hdet1 U hU
  have hdetS_abs : |B_sup.det| = 1 / (e.val : ℝ) := B_sup_det_abs_eq hm1' hpv_pos xs B_norm hdet1 U hU
  have hvalidChi : ValidChiNum chiNum := by
    cases hH : S.isHeavy
    · simpa only [chiNum, hH, Bool.false_eq_true, ↓reduceIte] using chiLight1Fifo_valid hm40 hm65
    · simpa only [chiNum, hH, ↓reduceIte] using chiHeavy1Fifo_valid hm40 hm65
  have hchi_pos : 0 < chiNum := lt_of_lt_of_le (by decide) (validChiNum_ge_1415 hvalidChi)
  have hchiR_pos : (0 : ℝ) < (chiNum : ℝ) / 1000 := div_pos (by exact_mod_cast hchi_pos) (by norm_num)
  have htPsi_ge8 : (8 / 10 : ℝ) ≤ t_psi := by
    rw [ht_psi]
    exact tPsi_ge_eight_tenths hm40 hm65 S.isHeavy S.isScaleA (fun hA => by
      rcases S.hactive with ⟨_, _, h2s, _, _⟩ | ⟨_, hF, _⟩ | ⟨_, hF, _, _⟩
      · exact h2s
      · rw [hF] at hA; cases hA
      · rw [hF] at hA; cases hA)
  have htPsi_pos : 0 < t_psi := lt_of_lt_of_le (by norm_num) htPsi_ge8
  have htPsi_le_real : t_psi ≤ t_real := by
    rw [ht_psi]; exact div_le_div_of_nonneg_right hs0_bds.1 hchiR_pos.le
  have htReal_pos : 0 < t_real := lt_of_lt_of_le htPsi_pos htPsi_le_real
  have hs0_eq_chi : s0_real = ((chiNum : ℝ) / 1000) * t_real := by
    dsimp only [t_real]; field_simp [hchiR_pos.ne']
  have hs0_pos : 0 < s0_real := by rw [hs0_eq_chi]; exact mul_pos hchiR_pos htReal_pos
  have hdual0 : dualGaussianMassNonzero B_sup t_real ≤ (S.e0_e9 : ℝ) / (FP_SCALE : ℝ) := by
    have hAtPsi : dualGaussianMassNonzero B_sup t_psi ≤ (S.e0_e9 : ℝ) / (FP_SCALE : ℝ) := by
      rw [dualGaussianMassNonzero_B_sup_eq hm1' hpv_pos xs B_norm hdet1 U hU]
      exact hGpsi.2.2.2.1
    exact (dualGaussianMassNonzero_anti B_sup hdetS htPsi_pos htPsi_le_real).trans hAtPsi
  let cycLens := if S.isHeavy then [4, 4, 5] else [5, 6]
  let rRands := if S.isHeavy then [3, 1, 1] else [4, 1]
  let aList := if S.isHeavy then aHeavy1Fifo m else aLight1Fifo m
  let CLists := buildCLists m cycLens aList
  let c1 := cycLens.getD 0 0
  let c2 := cycLens.getD 1 0
  let primR2 : List (Nat × Nat) :=
    [(1, 1), (2, 1), (3, 2)] ++
    (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
    (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
    (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
  let epsNat := eps1FifoParam cycLens rRands CLists primR2 m chiNum S.e0_e9 S.d2_e9
  let cert := evalTower1FifoNatParam m cycLens rRands aList chiNum S.e0_e9 S.d2_e9
  have hLf_eq : cycLens.sum = towerLevels S.isHeavy := by dsimp only [cycLens]; cases S.isHeavy <;> rfl
  obtain ⟨hefc_lt45, heden2_lt, henum2_lt, heden1_lt, henum1_lt, hem1s1_lt,
    hcert_ed2, hcert_en2, hcert_ed1, hcert_en1, hcert_em1, hcert_alpha, hcert_K1⟩ :
      (∀ j, 3 ≤ j → j ≤ cycLens.sum → epsNat (j - 1) (2 ^ (j - 3)) < 450000000) ∧
      cert.eden2_e9 < 450000000 ∧ cert.enum2_e9 < 450000000 ∧
      cert.eden1_e9 < 600000000 ∧ cert.enum1_e9 < 600000000 ∧
      cert.em1s1_e9 < 10 ^ 18 ∧
      cert.eden2_e9 = epsNat 1 1 ∧ cert.enum2_e9 = epsNat 2 2 ∧
      cert.eden1_e9 = ehFor S.e0_e9 chiNum ∧ cert.enum1_e9 = epsNat 1 1 ∧ cert.em1s1_e9 = epsNat 1 2 ∧
      (let f2_c := (mulUp (divUp (FP_SCALE + cert.enum2_e9) (FP_SCALE - cert.enum2_e9))
                          (divUp (FP_SCALE + cert.eden2_e9) (FP_SCALE - cert.eden2_e9)) : ℝ) / (FP_SCALE : ℝ)
       ((cert.K2_e9 : ℝ) / (FP_SCALE : ℝ)) ^ 2 * f2_c ≤ (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) ∧
      ((1 : ℝ) ≤ (cert.K2_e9 : ℝ) / (FP_SCALE : ℝ) → (1 : ℝ) ≤ (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) →
        (cert.K1_e9 : ℝ) / (FP_SCALE : ℝ) ≤
          (100001 / 100000 : ℝ) * ((cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) * ((cert.K2_e9 : ℝ) / (FP_SCALE : ℝ))) :=
    evalTower1FifoNatParam_cert_bounds S.isHeavy S.hcert_ok
  let emb : (Fin m → ℤ) → (Fin m → ℝ) := fun w => B_sup.mulVec (liftZ w)
  have hemb_add : ∀ u v, emb (fun j => u j + v j) = emb u + emb v := fun u v => by
    dsimp only [emb]
    have hl : liftZ (fun j => u j + v j) = liftZ u + liftZ v := funext fun j => by
      simp only [liftZ, Pi.add_apply, Int.cast_add]
    rw [hl, Matrix.mulVec_add]
  have hemb_two : ∀ u, emb (fun j => 2 * u j) = (2 : ℝ) • emb u := fun u => by
    dsimp only [emb]
    have hl : liftZ (fun j => 2 * u j) = (2 : ℝ) • liftZ u := funext fun j => by
      simp only [liftZ, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    rw [hl, Matrix.mulVec_smul]
  let sFn : ℕ → ℝ := fun l => Real.sqrt 2 ^ l * s0_real
  have hs_pos : ∀ l, 0 < sFn l := fun l => mul_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) l) hs0_pos
  have hs_step : ∀ l, sFn (l + 1) = Real.sqrt 2 * sFn l := fun l => by dsimp only [sFn]; rw [pow_succ']; ring
  let ZFn : ℕ → ℝ := fun l =>
    ∑' w : {w : Fin m → ℤ // cfg.lvlMem (l + 1) w}, gaussianRho (sFn l) (emb w.val)
  have hZ_sum : ∀ l, l ≤ cfg.L_f →
      HasSum (fun w : {w : Fin m → ℤ // cfg.lvlMem (l + 1) w} => gaussianRho (sFn l) (emb w.val)) (ZFn l) := fun l _ => by
    have hfull : Summable (fun w : Fin m → ℤ => gaussianRho (sFn l) (emb w)) := by
      simpa only [add_zero] using summable_latticeGaussian B_sup hdetS (hs_pos l) 0
    exact (hfull.comp_injective Subtype.val_injective).hasSum
  have hZ_pos : ∀ l, l ≤ cfg.L_f → 0 < ZFn l := fun l hl => by
    have h0 : cfg.lvlMem (l + 1) (fun _ => 0) := towerLvlMem_zero (l + 1)
    exact lt_of_lt_of_le (gaussianRho_pos _ _) ((hZ_sum l hl).summable.le_tsum ⟨fun _ => 0, h0⟩ fun _ _ => (gaussianRho_pos _ _).le)
  let getM : ∀ (mSub : ℕ), 1 ≤ mSub → mSub ≤ towerLevels S.isHeavy → InvMod2Matrix m := fun mSub hm1s hmLs =>
    let d := towerLevelDesc m S.isHeavy mSub
    let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
    have hc_lt : cFin.val < (if S.isHeavy then 3 else 2) := by
      have ht := towerLevelDesc_transitions ⟨m - 40, by omega⟩ S.isHeavy ⟨mSub - 1, by omega⟩
      simp only [show 40 + (m - 40) = m by omega, show mSub - 1 + 1 = mSub by omega] at ht
      have hci : d.cycIdx < (if S.isHeavy then 3 else 2) := ht.2.2.2.1
      have hci3 : d.cycIdx < 3 := by cases hH : S.isHeavy <;> simp only [hH, Bool.false_eq_true, ↓reduceIte] at hci <;> omega
      dsimp only [cFin]; rw [Nat.mod_eq_of_lt hci3]; exact hci
    s12InvMod2Matrix hm40 hm65 (hAlpha cFin hc_lt).1 (hAlpha cFin hc_lt).2
  have hGA_eps : ∀ (mSub r2 : ℕ) (hm1s : 1 ≤ mSub) (hmLs : mSub ≤ towerLevels S.isHeavy),
      ((mSub = 1 ∧ r2 = 1) ∨ (mSub = 1 ∧ r2 = 2) ∨ (mSub = 2 ∧ r2 = 2) ∨ (2 ≤ mSub ∧ r2 = 2 ^ (mSub - 2))) →
      epsNat mSub r2 < 10 ^ 18 →
      let d := towerLevelDesc m S.isHeavy mSub
      let B_lvl := ((2 ^ d.cShift : Nat) : ℝ) • B_sup
      let sc := Real.sqrt (r2 : ℝ) * s0_real
      dualGaussianMassNonzero B_lvl sc + cycleExtraDualMass B_lvl (getM mSub hm1s hmLs) (m - d.loBits) sc ≤
        (epsNat mSub r2 : ℝ) / (FP_SCALE : ℝ) := fun mSub r2 hm1s hmLs hq hlt => by
    have hsnd := goodAlphas_eps_sound hm40 hm65 S.isHeavy B_sup hdetS htReal_pos hvalidChi hs0_eq_chi
      S.he0_le hdual0 hGA mSub r2 hm1s hmLs hq hlt
    have hci_lt : (towerLevelDesc m S.isHeavy mSub).cycIdx < (if S.isHeavy then 3 else 2) := by
      have ht := towerLevelDesc_transitions ⟨m - 40, by omega⟩ S.isHeavy ⟨mSub - 1, by omega⟩
      simp only [show 40 + (m - 40) = m by omega, show mSub - 1 + 1 = mSub by omega] at ht
      exact ht.2.2.2.1
    have hci3 : (towerLevelDesc m S.isHeavy mSub).cycIdx < 3 := by
      cases hH : S.isHeavy <;> simp only [hH, Bool.false_eq_true, ↓reduceIte] at hci_lt <;> omega
    have hM_eq : getM mSub hm1s hmLs =
        s12InvMod2Matrix hm40 hm65 (hGA.1 (towerLevelDesc m S.isHeavy mSub).cycIdx hci_lt).1
          (hGA.1 (towerLevelDesc m S.isHeavy mSub).cycIdx hci_lt).2 := by
      dsimp only [getM, alphas]; congr 1
      exact congrArg (fun idx => (ps.map (flagPairAlpha m)).getD idx 0) (Nat.mod_eq_of_lt hci3)
    rw [hM_eq]; exact hsnd
  have hs_fc_eq : ∀ l, 3 ≤ l → sFn (l - 1) / 2 = Real.sqrt ((2 ^ (l - 3) : Nat) : ℝ) * s0_real := fun l hl3 => by
    dsimp only [sFn]
    have hsqp : Real.sqrt 2 ^ (l - 3) = Real.sqrt ((2 : ℝ) ^ (l - 3)) := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [show l - 1 = (l - 3) + 2 by omega, pow_add, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Nat.cast_pow, Nat.cast_ofNat, ← hsqp]
    ring
  have hs2_half_eq : sFn 2 / 2 = Real.sqrt ((1 : Nat) : ℝ) * s0_real := by
    dsimp only [sFn]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_one, Real.sqrt_one]; ring
  have hs1_eq : sFn 1 = Real.sqrt ((2 : Nat) : ℝ) * s0_real := by
    dsimp only [sFn]; rw [pow_one, Nat.cast_ofNat]
  let VfcFn : ℕ → ℝ := fun l =>
    if h : 3 ≤ l ∧ l ≤ cfg.L_f then
      let d := towerLevelDesc m S.isHeavy (l - 1)
      let B_lvl := ((2 ^ d.cShift : Nat) : ℝ) • B_sup
      (sFn (l - 1) / 2) ^ m / ((2 : ℝ) ^ (m - d.loBits) * |B_lvl.det|)
    else 1
  let efcFn : ℕ → ℝ := fun l =>
    if h : 3 ≤ l ∧ l ≤ cfg.L_f then
      let d := towerLevelDesc m S.isHeavy (l - 1)
      let B_lvl := ((2 ^ d.cShift : Nat) : ℝ) • B_sup
      let M := getM (l - 1) (by omega) (by have h2 := h.2; change l ≤ towerLevels S.isHeavy at h2; omega)
      dualGaussianMassNonzero B_lvl (sFn (l - 1) / 2) + cycleExtraDualMass B_lvl M (m - d.loBits) (sFn (l - 1) / 2)
    else 0
  have hefc_le_nat : ∀ j, 3 ≤ j → j ≤ cfg.L_f →
      0 ≤ efcFn j ∧ efcFn j ≤ (epsNat (j - 1) (2 ^ (j - 3)) : ℝ) / (FP_SCALE : ℝ) := fun j hj3 hjL => by
    dsimp only [efcFn]; rw [dite_eq_left ⟨hj3, hjL⟩]
    refine ⟨add_nonneg (dualGaussianMassNonzero_nonneg _ _) (cycleExtraDualMass_nonneg _ _ _ _), ?_⟩
    rw [hs_fc_eq j hj3]
    have hlt45 := hefc_lt45 j hj3 (hLf_eq.symm ▸ hjL)
    exact hGA_eps (j - 1) (2 ^ (j - 3)) (by omega) (by change j ≤ towerLevels S.isHeavy at hjL; omega)
      (Or.inr (Or.inr (Or.inr ⟨by omega, by rw [show j - 1 - 2 = j - 3 by omega]⟩))) (by omega)
  have hefc_bds : ∀ j, 3 ≤ j → j ≤ cfg.L_f → 0 ≤ efcFn j ∧ efcFn j < 1 := fun j hj3 hjL => by
    have ⟨h0, hle⟩ := hefc_le_nat j hj3 hjL
    have hlt45 := hefc_lt45 j hj3 (hLf_eq.symm ▸ hjL)
    refine ⟨h0, lt_of_le_of_lt hle ?_⟩
    rw [div_lt_one (by unfold FP_SCALE; positivity)]
    unfold FP_SCALE; exact_mod_cast (by omega : epsNat (j - 1) (2 ^ (j - 3)) < 10 ^ 9)
  have hLf_ge4 : 4 ≤ towerLevels S.isHeavy := by cases S.isHeavy <;> decide
  let d1 := towerLevelDesc m S.isHeavy 1
  let d2 := towerLevelDesc m S.isHeavy 2
  have hd1_cs : d1.cShift = 0 := hd12.1
  have hd1_a_eq : d1.loBits = d1.a := hd12.2.2.1
  have hd1_lo_le : d1.loBits ≤ m := hd12.2.2.2.1
  have hd1_a_ge34 : 34 ≤ d1.a := hd12.2.2.2.2.1
  have hd2_cs : d2.cShift = 0 := hd12.2.2.2.2.2
  let M1 := getM 1 le_rfl (by omega)
  let M2 := getM 2 (by decide) (by omega)
  let B_lvl1 := ((2 ^ d1.cShift : Nat) : ℝ) • B_sup
  let B_lvl2 := ((2 ^ d2.cShift : Nat) : ℝ) • B_sup
  have hBlvl1_eq : B_lvl1 = B_sup := by dsimp only [B_lvl1]; rw [hd1_cs, pow_zero, Nat.cast_one, one_smul]
  have hBlvl2_eq : B_lvl2 = B_sup := by dsimp only [B_lvl2]; rw [hd2_cs, pow_zero, Nat.cast_one, one_smul]
  let eden2R : ℝ := dualGaussianMassNonzero B_lvl1 (sFn 2 / 2) + cycleExtraDualMass B_lvl1 M1 (m - d1.loBits) (sFn 2 / 2)
  let enum2R : ℝ := dualGaussianMassNonzero B_lvl2 (sFn 1) + cycleExtraDualMass B_lvl2 M2 (m - d2.loBits) (sFn 1)
  let eden1R : ℝ := dualGaussianMassNonzero B_sup (s0_real / Real.sqrt 2)
  let em1s1R : ℝ := dualGaussianMassNonzero B_lvl1 (sFn 1) + cycleExtraDualMass B_lvl1 M1 (m - d1.loBits) (sFn 1)
  have heden2_le_nat : 0 ≤ eden2R ∧ eden2R ≤ (epsNat 1 1 : ℝ) / (FP_SCALE : ℝ) := by
    refine ⟨add_nonneg (dualGaussianMassNonzero_nonneg _ _) (cycleExtraDualMass_nonneg _ _ _ _), ?_⟩
    dsimp only [eden2R]; rw [hs2_half_eq]
    exact hGA_eps 1 1 le_rfl (by omega) (Or.inl ⟨rfl, rfl⟩) (by rw [← hcert_ed2]; omega)
  have henum2_le_nat : 0 ≤ enum2R ∧ enum2R ≤ (epsNat 2 2 : ℝ) / (FP_SCALE : ℝ) := by
    refine ⟨add_nonneg (dualGaussianMassNonzero_nonneg _ _) (cycleExtraDualMass_nonneg _ _ _ _), ?_⟩
    dsimp only [enum2R]; rw [hs1_eq]
    exact hGA_eps 2 2 (by decide) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by rw [← hcert_en2]; omega)
  have hem1s1_le_nat : 0 ≤ em1s1R ∧ em1s1R ≤ (epsNat 1 2 : ℝ) / (FP_SCALE : ℝ) := by
    refine ⟨add_nonneg (dualGaussianMassNonzero_nonneg _ _) (cycleExtraDualMass_nonneg _ _ _ _), ?_⟩
    dsimp only [em1s1R]; rw [hs1_eq]
    exact hGA_eps 1 2 le_rfl (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [← hcert_em1]; exact hem1s1_lt)
  have heden1_le_nat : 0 ≤ eden1R ∧ eden1R ≤ (ehFor S.e0_e9 chiNum : ℝ) / (FP_SCALE : ℝ) := by
    refine ⟨dualGaussianMassNonzero_nonneg _ _, ?_⟩
    have hchi_div : s0_real / Real.sqrt 2 = (((chiNum : ℝ) / 1000) / Real.sqrt 2) * t_real := by rw [hs0_eq_chi]; ring
    have hc_ge1 : (1 : ℝ) ≤ ((chiNum : ℝ) / 1000) / Real.sqrt 2 := by
      rw [one_le_div (Real.sqrt_pos.mpr (by norm_num))]
      have h1415 : (1415 / 1000 : ℝ) ≤ (chiNum : ℝ) / 1000 := by
        have hR : (1415 : ℝ) ≤ (chiNum : ℝ) := by exact_mod_cast validChiNum_ge_1415 hvalidChi
        linarith only [hR]
      have hsq2 : Real.sqrt 2 ≤ 1415 / 1000 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      linarith only [h1415, hsq2]
    have ht_le : t_real ≤ s0_real / Real.sqrt 2 := by
      rw [hchi_div]; exact le_mul_of_one_le_left htReal_pos.le hc_ge1
    have hrpow := dualGaussianMassNonzero_rpow_le B_sup hdetS htReal_pos ht_le
    have hrat_c : (s0_real / Real.sqrt 2) / t_real = ((chiNum : ℝ) / 1000) / Real.sqrt 2 := by
      rw [hchi_div, mul_div_cancel_right₀ _ htReal_pos.ne']
    have hsq_c : ((s0_real / Real.sqrt 2) / t_real) ^ 2 = ((chiNum : ℝ) / 1000) ^ 2 / 2 := by
      rw [hrat_c, div_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq_c] at hrpow
    have hmono := Real.rpow_le_rpow (dualGaussianMassNonzero_nonneg _ _) hdual0 (by positivity : (0 : ℝ) ≤ ((chiNum : ℝ) / 1000) ^ 2 / 2)
    exact (hrpow.trans hmono).trans (ehFor_sound S.he0_le hvalidChi le_rfl)
  have heden2_lt1 : eden2R < 1 := lt_of_le_of_lt heden2_le_nat.2 (by
    rw [div_lt_one (by unfold FP_SCALE; positivity), ← hcert_ed2]; unfold FP_SCALE; exact_mod_cast (by omega : cert.eden2_e9 < 10 ^ 9))
  have henum2_lt1 : enum2R < 1 := lt_of_le_of_lt henum2_le_nat.2 (by
    rw [div_lt_one (by unfold FP_SCALE; positivity), ← hcert_en2]; unfold FP_SCALE; exact_mod_cast (by omega : cert.enum2_e9 < 10 ^ 9))
  have heden1_lt6 : eden1R < 6 / 10 := lt_of_le_of_lt heden1_le_nat.2 (by
    rw [← hcert_ed1]; unfold FP_SCALE
    have hR : (cert.eden1_e9 : ℝ) < 600000000 := by exact_mod_cast heden1_lt
    linarith only [hR])
  let KTop : ℝ := ((1 + 21 / 10 ^ 8 : ℝ) / (1 - 21 / 10 ^ 8)) ^ m
  have hKTop_ge1 : 1 ≤ KTop := one_le_pow₀ ((one_le_div (by norm_num)).mpr (by norm_num))
  let KFn : ℕ → ℝ := towerKRec cfg.L_f KTop efcFn
  have hK_ge1 : ∀ l, 2 ≤ l → l ≤ cfg.L_f → 1 ≤ KFn l := fun l hl2 hlL =>
    (towerKRec_bounds cfg.L_f hKTop_ge1 hefc_bds l hl2 hlL).1
  have hK_step : ∀ l, 3 ≤ l → l ≤ cfg.L_f → KFn l ^ 2 * ((1 + efcFn l) / (1 - efcFn l)) ≤ KFn (l - 1) :=
    fun l hl3 hlL => (towerKRec_step cfg.L_f KTop efcFn hl3 hlL).symm.le
  have hK_le_K2 : ∀ l, 2 ≤ l → l ≤ cfg.L_f → KFn l ≤ KFn 2 :=
    towerKRec_le_K2 cfg.L_f hKTop_ge1 hefc_bds
  have hLf_cfg : cfg.L_f = cycLens.sum := hLf_eq.symm
  have hCertSound := evalTower1FifoNatParam_real_sound m cycLens rRands aList chiNum S.e0_e9 S.d2_e9
    (by omega) (by rw [hLf_eq]; omega) KFn efcFn eden2R enum2R eden1R eden2R em1s1R
    (by
      rw [hLf_eq]; change towerKRec (towerLevels S.isHeavy) KTop efcFn (towerLevels S.isHeavy) ≤ _
      rw [towerKRec_top]; dsimp only [KTop]; exact le_of_eq (by norm_num))
    (fun j hj2 hjL => lt_of_lt_of_le zero_lt_one (hK_ge1 j hj2 (by rw [hLf_cfg]; exact hjL)))
    (fun j hj3 hjL => (towerKRec_step cfg.L_f KTop efcFn hj3 (by rw [hLf_cfg]; exact hjL)).le)
    (fun j hj3 hjL => hefc_le_nat j hj3 (by rw [hLf_cfg]; exact hjL))
    ⟨heden2_le_nat, henum2_le_nat⟩
    ⟨heden1_le_nat, heden2_le_nat.2, hem1s1_le_nat⟩
    S.hcert_ok
  dsimp only at hCertSound
  set f2R : ℝ := ((1 + enum2R) / (1 - enum2R)) * ((1 + eden2R) / (1 - eden2R))
  set alphaR : ℝ := KFn 2 ^ 2 * f2R
  set KspanR : ℝ := KFn 2 ^ 3 * f2R
  have hK2_le_cert : KFn 2 ≤ (cert.K2_e9 : ℝ) / (FP_SCALE : ℝ) := hCertSound.1
  have hK2sq_lt : KFn 2 ^ 2 < 195 / 100 := hCertSound.2.1
  have halpha_le_cert : alphaR ≤ (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) := hCertSound.2.2.1
  have hL0_le : (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ) ≤
      (1 / KspanR ^ 2) * (1 - eden2R) / ((1 + eden1R) * (1 + em1s1R)) := hCertSound.2.2.2.2
  have hK2_capR : KFn 2 ≤ if S.isHeavy then 118 / 100 else 11605 / 10000 := by
    refine hK2_le_cert.trans ?_
    have hcapR : (cert.K2_e9 : ℝ) ≤ ((if S.isHeavy then 1180000000 else 1160500000 : Nat) : ℝ) := by
      exact_mod_cast S.hK2_cap
    cases hH : S.isHeavy <;> (
      simp only [hH, ↓reduceIte, Bool.false_eq_true] at hcapR ⊢
      push_cast at hcapR
      unfold FP_SCALE; linarith only [hcapR])
  have hK2_118 : KFn 2 ≤ 118 / 100 := by
    cases hH : S.isHeavy <;> simp only [hH, ↓reduceIte, Bool.false_eq_true] at hK2_capR <;> linarith only [hK2_capR]
  have hf2_ge1 : 1 ≤ f2R := one_le_mul_of_one_le_of_one_le
    ((one_le_div (by linarith only [henum2_lt1])).mpr (by linarith only [henum2_le_nat.1]))
    ((one_le_div (by linarith only [heden2_lt1])).mpr (by linarith only [heden2_le_nat.1]))
  have halpha_le14 : alphaR ≤ 14 := by
    have h1 : (1 + enum2R) / (1 - enum2R) ≤ (1 + 45 / 100 : ℝ) / (1 - 45 / 100) := by
      have he : enum2R ≤ 45 / 100 := henum2_le_nat.2.trans (by
        rw [← hcert_en2]; unfold FP_SCALE; have hR : (cert.enum2_e9 : ℝ) ≤ 450000000 := by exact_mod_cast henum2_lt.le
        linarith only [hR])
      rw [div_le_div_iff₀ (by linarith only [henum2_lt1]) (by norm_num)]; linarith only [he]
    have h2 : (1 + eden2R) / (1 - eden2R) ≤ (1 + 45 / 100 : ℝ) / (1 - 45 / 100) := by
      have he : eden2R ≤ 45 / 100 := heden2_le_nat.2.trans (by
        rw [← hcert_ed2]; unfold FP_SCALE; have hR : (cert.eden2_e9 : ℝ) ≤ 450000000 := by exact_mod_cast heden2_lt.le
        linarith only [hR])
      rw [div_le_div_iff₀ (by linarith only [heden2_lt1]) (by norm_num)]; linarith only [he]
    have hf2_le : f2R ≤ ((1 + 45 / 100 : ℝ) / (1 - 45 / 100)) ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h2 (div_nonneg (by linarith only [heden2_le_nat.1]) (by linarith only [heden2_lt1])) (by norm_num)
    dsimp only [alphaR]
    have hmul := mul_le_mul hK2sq_lt.le hf2_le (by linarith only [hf2_ge1]) (by norm_num)
    linarith only [hmul]
  set qMin2R : ℝ := ((1 - eden2R) / (1 + eden2R)) / ((2 ^ d2.a : Nat) : ℝ)
  set A0R : ℝ := ((2 ^ d1.a : Nat) : ℝ) * ((1 + em1s1R) / (1 - eden1R))
  set T_hit : ℝ := (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2
  set rhoG : ℝ := ∑' z : Fin m → ℤ,
    if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0
  have hrhoG_nn : 0 ≤ rhoG := tsum_nonneg fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl]
  set S_idealR : ℝ := ((1 - eden2R) / ((1 + eden1R) * (1 + em1s1R))) * (rhoG * |B_sup.det| / s0_real ^ m)
  have hcoset_sum_Z : ∀ (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f),
      ZFn l = ∑ c : Fin (2 ^ (cfg.desc l).a),
        ∑' u : {u : Fin m → ℤ // cfg.lvlMem l u},
          gaussianRho (sFn l) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha l hl1 hlL c j + 2 * u.val j)) :=
    fun l hl1 hlL => by
      let repL := towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha l hl1 hlL
      let toML : Fin (2 ^ (cfg.desc l).a) × {u : Fin m → ℤ // cfg.lvlMem l u} → {w : Fin m → ℤ // cfg.lvlMem (l + 1) w} :=
        fun p => ⟨fun j => repL p.1 j + 2 * p.2.val j,
          (towerLvlMem_shift_preserves hm40 hm65 hl1 hlL (towerLvlMem_rep_mem hm40 hm65 hAlpha hl1 hlL p.1) p.2.property).1⟩
      have hbij : Function.Bijective toML := by
        constructor
        · intro ⟨c1, u1⟩ ⟨c2, u2⟩ heq
          have hval : (fun j => repL c1 j + 2 * u1.val j) = (fun j => repL c2 j + 2 * u2.val j) := congrArg Subtype.val heq
          have hcos1 : towerCoset cfg l (fun j => repL c1 j + 2 * u1.val j) = c1.val := by
            unfold towerCoset; dsimp only [cfg, mkTowerConfig]
            rw [(towerLvlMem_shift_preserves hm40 hm65 hl1 hlL (towerLvlMem_rep_mem hm40 hm65 hAlpha hl1 hlL c1) u1.property).2]
            exact towerLvlMem_rep_cos hm40 hm65 hAlpha hl1 hlL c1
          have hcos2 : towerCoset cfg l (fun j => repL c2 j + 2 * u2.val j) = c2.val := by
            unfold towerCoset; dsimp only [cfg, mkTowerConfig]
            rw [(towerLvlMem_shift_preserves hm40 hm65 hl1 hlL (towerLvlMem_rep_mem hm40 hm65 hAlpha hl1 hlL c2) u2.property).2]
            exact towerLvlMem_rep_cos hm40 hm65 hAlpha hl1 hlL c2
          have hc : c1 = c2 := Fin.ext (by rw [← hcos1, ← hcos2]; exact congrArg (towerCoset cfg l) hval)
          subst hc
          exact Prod.ext rfl (Subtype.ext (funext fun j => by
            have h' : repL c1 j + 2 * u1.val j = repL c1 j + 2 * u2.val j := congrFun hval j
            exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (add_left_cancel h')))
        · intro w
          let c : Fin (2 ^ (cfg.desc l).a) := ⟨towerCoset cfg l w.val, towerCoset_lt hValid hl1 hlL w.val⟩
          obtain ⟨u, hu, _⟩ := towerLvlMem_cos_rep hm40 hm65 hAlpha hl1 hlL c w.property rfl
          exact ⟨(c, u), Subtype.ext (funext fun j => (hu j).symm)⟩
      let eP := Equiv.ofBijective toML hbij
      have hsumP : Summable (fun p : Fin (2 ^ (cfg.desc l).a) × {u : Fin m → ℤ // cfg.lvlMem l u} =>
          gaussianRho (sFn l) (emb (toML p).val)) :=
        eP.summable_iff.mpr (hZ_sum l hlL).summable
      dsimp only [ZFn]; rw [← eP.tsum_eq]
      change (∑' p : Fin (2 ^ (cfg.desc l).a) × {u : Fin m → ℤ // cfg.lvlMem l u},
        gaussianRho (sFn l) (emb (toML p).val)) = _
      rw [Summable.tsum_prod hsumP, tsum_fintype]
  have hsmooth_den2 : ∀ c : Fin (2 ^ (cfg.desc 2).a),
      let f := fun u : {w : Fin m → ℤ // cfg.lvlMem 2 w} =>
        gaussianRho (sFn 2) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 2 (by decide) (by change 2 ≤ towerLevels S.isHeavy; omega) c j + 2 * u.val j))
      let V := (sFn 2 / 2) ^ m / ((2 : ℝ) ^ (m - d1.loBits) * |B_lvl1.det|)
      Summable f ∧ V * (1 - eden2R) ≤ (∑' u, f u) ∧ (∑' u, f u) ≤ V * (1 + eden2R) := fun c => by
    have hsm := towerLvlMem_shifted_smoothing hm40 hm65 S.isHeavy alphas hAlpha B_sup hdetS 1 le_rfl (by omega)
      (div_pos (hs_pos 2) (by norm_num : (0 : ℝ) < 2))
      ((1 / 2 : ℝ) • B_sup.mulVec (liftZ (towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 2 (by decide) (by omega) c)))
    have hpt : (fun u : {w : Fin m → ℤ // cfg.lvlMem 2 w} =>
          gaussianRho (sFn 2) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 2 (by decide) (by omega) c j + 2 * u.val j))) =
        (fun u => gaussianRho (sFn 2 / 2) (B_sup.mulVec (liftZ u.val) +
          (1 / 2 : ℝ) • B_sup.mulVec (liftZ (towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 2 (by decide) (by omega) c)))) :=
      funext fun u => by simpa only [add_zero] using gaussianRho_shift_two_mul B_sup (hs_pos 2) _ u.val 0
    dsimp only; rw [hpt]; exact hsm
  have hsmooth_num2 : ∀ z : {w : Fin m → ℤ // cfg.lvlMem 2 w},
      let Ssum := ∑ c : Fin (2 ^ (cfg.desc 2).a), ∑' u : {w : Fin m → ℤ // cfg.lvlMem 2 w},
        gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 2 (by decide) (by omega) c j + 2 * u.val j) - emb z.val)
      let V := (sFn 1) ^ m / ((2 : ℝ) ^ (m - d2.loBits) * |B_lvl2.det|)
      (∀ c : Fin (2 ^ (cfg.desc 2).a), Summable fun u : {w : Fin m → ℤ // cfg.lvlMem 2 w} =>
        gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 2 (by decide) (by omega) c j + 2 * u.val j) - emb z.val)) ∧
      V * (1 - enum2R) ≤ Ssum ∧ Ssum ≤ V * (1 + enum2R) := fun z => by
    have hsm := towerLvlMem_shifted_smoothing hm40 hm65 S.isHeavy alphas hAlpha B_sup hdetS 2 (by decide) (by omega)
      (hs_pos 1) (-emb z.val)
    let rep2 := towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 2 (by decide) (by omega)
    let toM3 : Fin (2 ^ (cfg.desc 2).a) × {u : Fin m → ℤ // cfg.lvlMem 2 u} → {w : Fin m → ℤ // cfg.lvlMem 3 w} :=
      fun p => ⟨fun j => rep2 p.1 j + 2 * p.2.val j,
        (towerLvlMem_shift_preserves hm40 hm65 (by decide) (by omega) (towerLvlMem_rep_mem hm40 hm65 hAlpha (by decide) (by omega) p.1) p.2.property).1⟩
    have hbij : Function.Bijective toM3 := by
      constructor
      · intro ⟨c1, u1⟩ ⟨c2, u2⟩ heq
        have hval : (fun j => rep2 c1 j + 2 * u1.val j) = (fun j => rep2 c2 j + 2 * u2.val j) := congrArg Subtype.val heq
        have hcos1 : towerCoset cfg 2 (fun j => rep2 c1 j + 2 * u1.val j) = c1.val := by
          unfold towerCoset; dsimp only [cfg, mkTowerConfig]
          rw [(towerLvlMem_shift_preserves hm40 hm65 (by decide) (by omega) (towerLvlMem_rep_mem hm40 hm65 hAlpha (by decide) (by omega) c1) u1.property).2]
          exact towerLvlMem_rep_cos hm40 hm65 hAlpha (by decide) (by omega) c1
        have hcos2 : towerCoset cfg 2 (fun j => rep2 c2 j + 2 * u2.val j) = c2.val := by
          unfold towerCoset; dsimp only [cfg, mkTowerConfig]
          rw [(towerLvlMem_shift_preserves hm40 hm65 (by decide) (by omega) (towerLvlMem_rep_mem hm40 hm65 hAlpha (by decide) (by omega) c2) u2.property).2]
          exact towerLvlMem_rep_cos hm40 hm65 hAlpha (by decide) (by omega) c2
        have hc : c1 = c2 := Fin.ext (by rw [← hcos1, ← hcos2]; exact congrArg (towerCoset cfg 2) hval)
        subst hc
        exact Prod.ext rfl (Subtype.ext (funext fun j => by
          have h' : rep2 c1 j + 2 * u1.val j = rep2 c1 j + 2 * u2.val j := congrFun hval j
          exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (add_left_cancel h')))
      · intro w
        let c : Fin (2 ^ (cfg.desc 2).a) := ⟨towerCoset cfg 2 w.val, towerCoset_lt hValid (by decide) (by change 2 ≤ towerLevels S.isHeavy; omega) w.val⟩
        obtain ⟨u, hu, _⟩ := towerLvlMem_cos_rep hm40 hm65 hAlpha (by decide) (by omega) c w.property rfl
        exact ⟨(c, u), Subtype.ext (funext fun j => (hu j).symm)⟩
    let eP := Equiv.ofBijective toM3 hbij
    have hsumP : Summable (fun p : Fin (2 ^ (cfg.desc 2).a) × {u : Fin m → ℤ // cfg.lvlMem 2 u} =>
        gaussianRho (sFn 1) (emb (toM3 p).val + -emb z.val)) := eP.summable_iff.mpr hsm.1
    have hsum_c : ∀ c, Summable (fun u : {w : Fin m → ℤ // cfg.lvlMem 2 w} =>
        gaussianRho (sFn 1) (emb (fun j => rep2 c j + 2 * u.val j) - emb z.val)) := fun c => by
      simp_rw [sub_eq_add_neg]; exact (summable_prod_of_nonneg fun _ => (gaussianRho_pos _ _).le).mp hsumP |>.1 c
    have htot_eq : (∑ c : Fin (2 ^ (cfg.desc 2).a), ∑' u : {w : Fin m → ℤ // cfg.lvlMem 2 w},
          gaussianRho (sFn 1) (emb (fun j => rep2 c j + 2 * u.val j) - emb z.val)) =
        ∑' w : {w : Fin m → ℤ // cfg.lvlMem 3 w}, gaussianRho (sFn 1) (emb w.val + -emb z.val) := by
      symm; rw [← eP.tsum_eq]
      change (∑' p : Fin (2 ^ (cfg.desc 2).a) × {u : Fin m → ℤ // cfg.lvlMem 2 u},
        gaussianRho (sFn 1) (emb (toM3 p).val + -emb z.val)) = _
      rw [Summable.tsum_prod hsumP, tsum_fintype]
      simp_rw [sub_eq_add_neg]; rfl
    dsimp only; rw [htot_eq]; exact ⟨hsum_c, hsm.2.1, hsm.2.2⟩
  have hsmooth_L1_cos : ∀ c : Fin (2 ^ (cfg.desc 1).a),
      let V0 := (s0_real / Real.sqrt 2) ^ m / |B_sup.det|
      let f := fun u : Fin m → ℤ =>
        gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u j))
      Summable f ∧ V0 * (1 - eden1R) ≤ (∑' u, f u) ∧ (∑' u, f u) ≤ V0 * (1 + eden1R) := fun c => by
    have hs1h : sFn 1 / 2 = s0_real / Real.sqrt 2 := by
      dsimp only [sFn]; rw [pow_one]
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq]; rw [Real.sq_sqrt (by norm_num)]
    have hpt : (fun u : Fin m → ℤ =>
          gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u j))) =
        (fun u => gaussianRho (s0_real / Real.sqrt 2) (B_sup.mulVec (liftZ u) +
          (1 / 2 : ℝ) • B_sup.mulVec (liftZ (towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c)))) :=
      funext fun u => by
        rw [← hs1h]; simpa only [add_zero] using gaussianRho_shift_two_mul B_sup (hs_pos 1) _ u 0
    have hbd := latticeGaussianMass_shift_bounds B_sup hdetS (div_pos hs0_pos (Real.sqrt_pos.mpr (by norm_num)))
      (le_refl eden1R)
      ((1 / 2 : ℝ) • B_sup.mulVec (liftZ (towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c)))
    dsimp only; rw [hpt]
    exact ⟨summable_latticeGaussian B_sup hdetS (div_pos hs0_pos (Real.sqrt_pos.mpr (by norm_num))) _, hbd.1, hbd.2⟩
  -- Build `G : GoodTowerData cfg sb isShort` behind an existential so `G` stays 100% OPAQUE!
  have hG_ex : ∃ G : GoodTowerData cfg sb isShort,
      G.K 2 = KFn 2 ∧ (∀ l, 2 ≤ l → l ≤ cfg.L_f → G.K l ≤ G.K 2) ∧
      G.f2 = f2R ∧ G.alpha = alphaR ∧ G.A0 = A0R ∧ G.S_ideal = S_idealR ∧
      G.qMin2 = qMin2R ∧ (∀ l, 1 ≤ l → l ≤ cfg.L_f → G.babaiTail l ≤ Real.sqrt ((86 / 1000 : ℝ) ^ m)) := by
    let G0 : GoodTowerData cfg sb isShort :=
    { hValid := hValid
      hm1 := hm1
      hWarm3_zero := rfl
      hKlein := hKlein
      emb := emb
      hemb_add := hemb_add
      hemb_two := hemb_two
      s := sFn
      hs_pos := fun l _ => hs_pos l
      hs_step := fun l _ => hs_step l
      Z := ZFn
      hZ_pos := hZ_pos
      hZ_sum := hZ_sum
      hLvlMono := fun l hl1 hlL _ hw => towerLvlMem_mono hm40 hm65 hl1 hlL hw
      hLvlAdd := fun _ _ _ _ hu hv => towerLvlMem_add hm40 hm65 hu hv
      hLvlSub := fun _ _ _ _ hu hv => towerLvlMem_sub hm40 hm65 hu hv
      rep := fun l hl1 hlL c => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha l hl1 hlL c
      hrep_mem := fun l hl1 hlL c => towerLvlMem_rep_mem hm40 hm65 hAlpha hl1 hlL c
      hrep_cos := fun l hl1 hlL c => towerLvlMem_rep_cos hm40 hm65 hAlpha hl1 hlL c
      hcos_rep := fun l hl1 hlL c _ hw hcos => towerLvlMem_cos_rep hm40 hm65 hAlpha hl1 hlL c hw hcos
      hrep_shift := fun l hl1 hlL c u => by
        have h := towerLvlMem_shift_preserves hm40 hm65 hl1 hlL (towerLvlMem_rep_mem hm40 hm65 hAlpha hl1 hlL c) u.property
        refine ⟨h.1, ?_⟩
        unfold towerCoset; dsimp only [cfg, mkTowerConfig]; rw [h.2]; exact towerLvlMem_rep_cos hm40 hm65 hAlpha hl1 hlL c
      K := KFn
      hK_ge1 := hK_ge1
      hTop_supp := fun w hw => by
        rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hw
        rcases hw with ⟨z, _, rfl⟩
        dsimp only [cfg, mkTowerConfig]; unfold towerLvlMem
        rw [ite_eq_left (Nat.lt_succ_self _)]
        intro j; exact ⟨z j, by ring⟩
      hTop_K := by
        have hKTop_eq : KFn cfg.L_f = ((1 + 21 / 10 ^ 8 : ℝ) / (1 - 21 / 10 ^ 8)) ^ m := towerKRec_top _ _ _
        rw [hKTop_eq]
        obtain ⟨a, b, ha, hab, hba, hrat⟩ := hKlein.fullPMF_densityRatio (hZ_pos cfg.L_f le_rfl)
        refine ⟨a, b, ha, hab, hba, fun w => ?_⟩
        have h2t_pos : (0 : ℤ) < (2 ^ cfg.topShift : ℤ) := by positivity
        have hdiv : ∀ j : Fin m, (2 ^ cfg.topShift : ℤ) ∣ w.val j := by
          have hw := w.property; dsimp only [cfg, mkTowerConfig] at hw ⊢; unfold towerLvlMem at hw
          rw [ite_eq_left (Nat.lt_succ_self _)] at hw; exact hw
        let z : Fin m → ℤ := fun j => w.val j / (2 ^ cfg.topShift : ℤ)
        have hw_z : (fun j => z j * (2 ^ cfg.topShift : ℤ)) = w.val := funext fun j => by
          rcases hdiv j with ⟨q, hq⟩; dsimp only [z]
          rw [hq, Int.mul_ediv_cancel_left _ h2t_pos.ne', mul_comm]
        have hpmf_eq : pmfR (hKlein.fullPMF.map (fun z' j => z' j * (2 ^ cfg.topShift : ℤ))) w.val =
            (hKlein.fullPMF z).toReal := by
          unfold pmfR; congr 1
          rw [PMF.map_apply, tsum_eq_single z]
          · split_ifs with hcond
            · rfl
            · exact absurd hw_z.symm hcond
          · intro z' hne; rw [ite_eq_right]; intro heq; apply hne
            funext j
            have hj := congrFun (heq.symm.trans hw_z.symm) j
            exact mul_right_cancel₀ h2t_pos.ne' hj
        have hsTop_eq : sFn cfg.L_f = ((2 ^ cfg.topShift : Nat) : ℝ) * hKlein.s_top := by
          dsimp only [sFn, s0_real, cfg, mkTowerConfig]
          cases hH : S.isHeavy
          · change Real.sqrt 2 ^ 11 * (hKlein.s_top / (8 * Real.sqrt 2)) = ((2 ^ 2 : Nat) : ℝ) * hKlein.s_top
            have h11 : Real.sqrt 2 ^ 11 = (Real.sqrt 2 ^ 2) ^ 5 * Real.sqrt 2 := by ring
            rw [h11, Real.sq_sqrt (by norm_num)]
            have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            push_cast; field_simp [hsq]; ring
          · change Real.sqrt 2 ^ 13 * (hKlein.s_top / (8 * Real.sqrt 2)) = ((2 ^ 3 : Nat) : ℝ) * hKlein.s_top
            have h13 : Real.sqrt 2 ^ 13 = (Real.sqrt 2 ^ 2) ^ 6 * Real.sqrt 2 := by ring
            rw [h13, Real.sq_sqrt (by norm_num)]
            have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            push_cast; field_simp [hsq]; ring
        have hwt_eq : gsGaussianWeight hKlein.r hKlein.mu hKlein.s_top z = gaussianRho (sFn cfg.L_f) (emb w.val) := by
          unfold gsGaussianWeight gaussianRho
          have hgs : ∑ j : Fin m, gsCoord hKlein.r hKlein.mu z j ^ 2 = vecSqNorm (emb z) := by
            have h1 := hgsNorm z
            unfold gsNorm at h1
            rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
          rw [hgs, hsTop_eq]
          have hl : liftZ (w.val : Fin m → ℤ) = ((2 ^ cfg.topShift : Nat) : ℝ) • liftZ z := funext fun j => by
            have hj := congrFun hw_z j
            change ((w.val j : ℤ) : ℝ) = ((2 ^ cfg.topShift : Nat) : ℝ) * (z j : ℝ)
            rw [← hj]; push_cast; ring
          dsimp only [emb]
          have hmv : B_sup.mulVec (liftZ (w.val : Fin m → ℤ)) = ((2 ^ cfg.topShift : Nat) : ℝ) • B_sup.mulVec (liftZ z) := by
            rw [← Matrix.mulVec_smul]; congr 1
          rw [show B_sup.mulVec (liftZ w.val) = ((2 ^ cfg.topShift : Nat) : ℝ) • B_sup.mulVec (liftZ z) from hmv,
              vecSqNorm_smul, mul_pow]
          congr 1; field_simp [(by positivity : ((2 ^ cfg.topShift : Nat) : ℝ) ≠ 0), hKlein.hs_pos.ne']
        have hres := hrat z
        dsimp only at hres
        rw [hwt_eq, ← hpmf_eq] at hres
        exact hres
      V_fc := VfcFn
      efc := efcFn
      hVfc_pos := fun l hl3 hlL => by
        dsimp only [VfcFn]; rw [dite_eq_left ⟨hl3, hlL⟩]
        have hBlvl : (((2 ^ (towerLevelDesc m S.isHeavy (l - 1)).cShift : Nat) : ℝ) • B_sup).det ≠ 0 := by
          rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero _ (by positivity)) hdetS
        exact div_pos (pow_pos (div_pos (hs_pos (l - 1)) (by norm_num)) m) (mul_pos (by positivity) (abs_pos.mpr hBlvl))
      hefc_bounds := hefc_bds
      hK_step := hK_step
      hsmooth_fc := fun l hl3 hlL c z => by
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        have hlL' : l' + 1 ≤ towerLevels S.isHeavy := hlL
        dsimp only [VfcFn, efcFn]; rw [dite_eq_left ⟨hl3, hlL⟩, dite_eq_left ⟨hl3, hlL⟩]
        have hsm := towerLvlMem_shifted_smoothing hm40 hm65 S.isHeavy alphas hAlpha B_sup hdetS l' (by omega)
          (by omega) (div_pos (hs_pos l') (by norm_num : (0 : ℝ) < 2))
          ((1 / 2 : ℝ) • (B_sup.mulVec (liftZ (towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha (l' + 1) (by omega) hlL' c)) + -emb z.val))
        have hpt : (fun u : {w : Fin m → ℤ // towerLvlMem m S.isHeavy alphas (l' + 1) w} =>
              gaussianRho (sFn l') (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha (l' + 1) (by omega) hlL' c j + 2 * u.val j) - emb z.val)) =
            (fun u => gaussianRho (sFn l' / 2) (B_sup.mulVec (liftZ u.val) +
              (1 / 2 : ℝ) • (B_sup.mulVec (liftZ (towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha (l' + 1) (by omega) hlL' c)) + -emb z.val))) :=
          funext fun u => by
            rw [sub_eq_add_neg]; exact gaussianRho_shift_two_mul B_sup (hs_pos l') _ u.val (-emb z.val)
        have hsm' := hsm
        dsimp only at hsm'
        rw [← hpt] at hsm'
        exact hsm'
      V_den := fun _ => (sFn 2 / 2) ^ m / ((2 : ℝ) ^ (m - d1.loBits) * |B_lvl1.det|)
      V_num := fun _ => (sFn 1) ^ m / ((2 : ℝ) ^ (m - d2.loBits) * |B_lvl2.det|)
      eden := fun _ => eden2R
      enum := fun _ => enum2R
      hVden_pos := fun _ _ => div_pos (pow_pos (div_pos (hs_pos 2) (by norm_num)) m)
        (mul_pos (by positivity) (by rw [hBlvl1_eq]; exact abs_pos.mpr hdetS))
      hVnum_pos := fun _ _ => div_pos (pow_pos (hs_pos 1) m)
        (mul_pos (by positivity) (by rw [hBlvl2_eq]; exact abs_pos.mpr hdetS))
      heden_bds := fun _ _ => ⟨heden2_le_nat.1, heden2_lt1⟩
      henum_bds := fun _ _ => ⟨henum2_le_nat.1, henum2_lt1⟩
      hsmooth_den := fun l hl c => by subst hl; exact hsmooth_den2 c
      hsmooth_num := fun l hl z => by subst hl; exact hsmooth_num2 z
      f2 := f2R
      alpha := alphaR
      K_span := KspanR
      hf2_def := rfl
      halpha_def := rfl
      hKspan_def := rfl
      hR2_lt2 := by linarith only [hK2sq_lt]
      qMin2 := qMin2R
      hqMin2_pos := div_pos (div_pos (by linarith only [heden2_lt1]) (by linarith only [heden2_le_nat.1])) (by positivity)
      hq2_cos_ge := fun c => by
        set V := (sFn 2 / 2) ^ m / ((2 : ℝ) ^ (m - d1.loBits) * |B_lvl1.det|)
        have hV_pos : 0 < V := div_pos (pow_pos (div_pos (hs_pos 2) (by norm_num)) m)
          (mul_pos (by positivity) (by rw [hBlvl1_eq]; exact abs_pos.mpr hdetS))
        have hZ2_le : ZFn 2 ≤ ((2 ^ d2.a : Nat) : ℝ) * (V * (1 + eden2R)) := by
          rw [hcoset_sum_Z 2 (by decide) (by change 2 ≤ towerLevels S.isHeavy; omega)]
          calc (∑ c' : Fin (2 ^ (cfg.desc 2).a), _)
              ≤ ∑ _c' : Fin (2 ^ (cfg.desc 2).a), V * (1 + eden2R) :=
                Finset.sum_le_sum fun c' _ => (hsmooth_den2 c').2.2
            _ = ((2 ^ d2.a : Nat) : ℝ) * (V * (1 + eden2R)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
        have hZ2_p := hZ_pos 2 (by change 2 ≤ towerLevels S.isHeavy; omega)
        dsimp only [qMin2R]
        calc ((1 - eden2R) / (1 + eden2R)) / ((2 ^ d2.a : Nat) : ℝ)
            = (V * (1 - eden2R)) / (((2 ^ d2.a : Nat) : ℝ) * (V * (1 + eden2R))) := by
              field_simp [hV_pos.ne', (by linarith only [heden2_le_nat.1] : (1 + eden2R) ≠ 0), (by positivity : ((2 ^ d2.a : Nat) : ℝ) ≠ 0)]
          _ ≤ (V * (1 - eden2R)) / ZFn 2 :=
              div_le_div_of_nonneg_left (mul_nonneg hV_pos.le (by linarith only [heden2_lt1])) hZ2_p hZ2_le
          _ ≤ _ := div_le_div_of_nonneg_right (hsmooth_den2 c).2.1 hZ2_p.le
      A0 := A0R
      S_ideal := S_idealR
      hA0_pos := mul_pos (by positivity) (div_pos (by linarith only [hem1s1_le_nat.1]) (by linarith only [heden1_lt6]))
      hS_nn := mul_nonneg (div_nonneg (by linarith only [heden2_lt1])
        (mul_nonneg (by linarith only [heden1_le_nat.1]) (by linarith only [hem1s1_le_nat.1])))
        (div_nonneg (mul_nonneg hrhoG_nn (abs_nonneg _)) (pow_pos hs0_pos m).le)
      hN1_pos := hN1_pos
      hq1_cos_bds := fun c => by
        let e1 : (Fin m → ℤ) ≃ {w : Fin m → ℤ // cfg.lvlMem 1 w} :=
          { toFun := fun u => ⟨u, by
              dsimp only [cfg, mkTowerConfig]; unfold towerLvlMem
              simp only [show ¬(towerLevels S.isHeavy < 1) by omega, show ¬(2 ≤ 1) by decide, ↓reduceIte]⟩,
            invFun := fun u => u.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hts_eq : ∀ c' : Fin (2 ^ (cfg.desc 1).a),
            (∑' u : {w : Fin m → ℤ // cfg.lvlMem 1 w},
              gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c' j + 2 * u.val j))) =
            ∑' u : Fin m → ℤ,
              gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c' j + 2 * u j)) :=
          fun c' => (e1.tsum_eq _).symm
        set V0 : ℝ := (s0_real / Real.sqrt 2) ^ m / |B_sup.det|
        have hV0_pos : 0 < V0 := div_pos (pow_pos (div_pos hs0_pos (Real.sqrt_pos.mpr (by norm_num))) m) (abs_pos.mpr hdetS)
        have hZ1_p := hZ_pos 1 (by change 1 ≤ towerLevels S.isHeavy; omega)
        have hsmZ1 := towerLvlMem_shifted_smoothing hm40 hm65 S.isHeavy alphas hAlpha B_sup hdetS 1 le_rfl (by omega) (hs_pos 1) 0
        have hV1_eq : (sFn 1) ^ m / ((2 : ℝ) ^ (m - d1.loBits) * |B_lvl1.det|) = ((2 ^ d1.a : Nat) : ℝ) * V0 := by
          rw [hBlvl1_eq, hd1_a_eq]; dsimp only [sFn, V0]; rw [pow_one]
          have h2a : (2 : ℝ) ^ m = (2 : ℝ) ^ d1.a * (2 : ℝ) ^ (m - d1.a) := by
            rw [← pow_add]; congr 1; omega
          have hsq : (Real.sqrt 2 * s0_real) ^ m = (2 : ℝ) ^ m * (s0_real / Real.sqrt 2) ^ m := by
            rw [← mul_pow]; congr 1
            have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp [hsq2]; rw [Real.sq_sqrt (by norm_num)]
          rw [hsq, h2a, Nat.cast_pow, Nat.cast_ofNat]
          field_simp [(by positivity : (2 : ℝ) ^ (m - d1.a) ≠ 0), (abs_pos.mpr hdetS).ne']
        have hZ1_ub : ZFn 1 ≤ ((2 ^ d1.a : Nat) : ℝ) * V0 * (1 + em1s1R) := by
          have h := hsmZ1.2.2; simp only [add_zero] at h; rw [hV1_eq] at h; exact h
        have hZ1_lb : ((2 ^ d1.a : Nat) : ℝ) * (V0 * (1 - eden1R)) ≤ ZFn 1 := by
          rw [hcoset_sum_Z 1 le_rfl (by change 1 ≤ towerLevels S.isHeavy; omega)]
          calc ((2 ^ d1.a : Nat) : ℝ) * (V0 * (1 - eden1R))
              = ∑ _c' : Fin (2 ^ (cfg.desc 1).a), V0 * (1 - eden1R) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
            _ ≤ ∑ c' : Fin (2 ^ (cfg.desc 1).a), _ := Finset.sum_le_sum fun c' _ => by
                rw [hts_eq c']; exact (hsmooth_L1_cos c').2.1
        have hgoal_q1 :
            1 / A0R ≤ (∑' u : Fin m → ℤ,
              gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u j))) / ZFn 1 ∧
            KFn 2 * ((∑' u : Fin m → ℤ,
              gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u j))) / ZFn 1) ≤ 1 / 2 := by
          constructor
          · dsimp only [A0R]
            calc 1 / (((2 ^ d1.a : Nat) : ℝ) * ((1 + em1s1R) / (1 - eden1R)))
                = (V0 * (1 - eden1R)) / (((2 ^ d1.a : Nat) : ℝ) * V0 * (1 + em1s1R)) := by
                  field_simp [hV0_pos.ne', (by linarith only [heden1_lt6] : 1 - eden1R ≠ 0),
                    (by linarith only [hem1s1_le_nat.1] : 1 + em1s1R ≠ 0), (by positivity : ((2 ^ d1.a : Nat) : ℝ) ≠ 0)]
              _ ≤ (V0 * (1 - eden1R)) / ZFn 1 :=
                  div_le_div_of_nonneg_left (mul_nonneg hV0_pos.le (by linarith only [heden1_lt6])) hZ1_p hZ1_ub
              _ ≤ _ := div_le_div_of_nonneg_right (hsmooth_L1_cos c).2.1 hZ1_p.le
          · have hqc_ub : (∑' u : Fin m → ℤ,
                gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u j))) / ZFn 1 ≤
                ((1 + eden1R) / (1 - eden1R)) / ((2 ^ d1.a : Nat) : ℝ) := by
              calc _ ≤ (V0 * (1 + eden1R)) / ZFn 1 := div_le_div_of_nonneg_right (hsmooth_L1_cos c).2.2 hZ1_p.le
                _ ≤ (V0 * (1 + eden1R)) / (((2 ^ d1.a : Nat) : ℝ) * (V0 * (1 - eden1R))) :=
                    div_le_div_of_nonneg_left (mul_nonneg hV0_pos.le (by linarith only [heden1_le_nat.1]))
                      (mul_pos (by positivity) (mul_pos hV0_pos (by linarith only [heden1_lt6]))) hZ1_lb
                _ = ((1 + eden1R) / (1 - eden1R)) / ((2 ^ d1.a : Nat) : ℝ) := by
                    field_simp [hV0_pos.ne', (by linarith only [heden1_lt6] : 1 - eden1R ≠ 0), (by positivity : ((2 ^ d1.a : Nat) : ℝ) ≠ 0)]
            have hrat4 : (1 + eden1R) / (1 - eden1R) ≤ 4 := by
              rw [div_le_iff₀ (by linarith only [heden1_lt6])]; linarith only [heden1_lt6]
            have h2a_ge16 : (16 : ℝ) ≤ ((2 ^ d1.a : Nat) : ℝ) := by
              have h16 : 16 ≤ 2 ^ d1.a := le_trans (by decide : 16 ≤ 2 ^ 34) (Nat.pow_le_pow_right (by decide) hd1_a_ge34)
              exact_mod_cast h16
            have hqc_le : ((1 + eden1R) / (1 - eden1R)) / ((2 ^ d1.a : Nat) : ℝ) ≤ 4 / 16 :=
              (div_le_div_of_nonneg_right hrat4 (by positivity)).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2a_ge16)
            have hmul := mul_le_mul hK2_118 (hqc_ub.trans hqc_le)
              (div_nonneg (tsum_nonneg fun _ => (gaussianRho_pos _ _).le) hZ1_p.le) (by norm_num)
            linarith only [hmul]
        rw [← hts_eq c] at hgoal_q1
        exact hgoal_q1
      hS_ideal_le := by
        let e1 : (Fin m → ℤ) ≃ {w : Fin m → ℤ // cfg.lvlMem 1 w} :=
          { toFun := fun u => ⟨u, by
              dsimp only [cfg, mkTowerConfig]; unfold towerLvlMem
              simp only [show ¬(towerLevels S.isHeavy < 1) by omega, show ¬(2 ≤ 1) by decide, ↓reduceIte]⟩,
            invFun := fun u => u.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hsum_eq_e1 : ∀ c : Fin (2 ^ (cfg.desc 1).a),
            let qc := (∑' u : {w : Fin m → ℤ // cfg.lvlMem 1 w},
              gaussianRho (sFn 1) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u.val j))) / ZFn 1
            let qc' := (∑' u : Fin m → ℤ,
              gaussianRho (Real.sqrt 2 * s0_real) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u j))) / ZFn 1
            (∑' u : {w : Fin m → ℤ // cfg.lvlMem 1 w},
              let wu := fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u.val j
              (gaussianRho (sFn 1) (emb wu) / ZFn 1) *
              (∑' v : {w : Fin m → ℤ // cfg.lvlMem 1 w},
                let wv := fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * v.val j
                if isShort (fun j => (wu j + wv j) / 2) then gaussianRho (sFn 1) (emb wv) / (ZFn 1 * qc) else 0)) =
            (∑' u : Fin m → ℤ,
              let wu := fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u j
              (gaussianRho (Real.sqrt 2 * s0_real) (emb wu) / ZFn 1) *
              (∑' v : Fin m → ℤ,
                let wv := fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * v j
                if isShort (fun j => (wu j + wv j) / 2) = true then gaussianRho (Real.sqrt 2 * s0_real) (emb wv) / (ZFn 1 * qc') else 0)) :=
          fun c => by
            dsimp only
            have hs1_r : sFn 1 = Real.sqrt 2 * s0_real := by dsimp only [sFn]; rw [pow_one]
            rw [← e1.tsum_eq]
            refine tsum_congr fun u => ?_
            rw [hs1_r]; congr 1
            rw [← e1.tsum_eq]
            refine tsum_congr fun v => ?_
            have hqc : (∑' u' : {w : Fin m → ℤ // cfg.lvlMem 1 w},
                  gaussianRho (Real.sqrt 2 * s0_real) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u'.val j))) =
                ∑' u' : Fin m → ℤ,
                  gaussianRho (Real.sqrt 2 * s0_real) (emb (fun j => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c j + 2 * u' j)) :=
              (e1.tsum_eq _).symm
            rw [hqc]; rfl
        have hs1_r : sFn 1 = Real.sqrt 2 * s0_real := by dsimp only [sFn]; rw [pow_one]
        have hsmZ1 := towerLvlMem_shifted_smoothing hm40 hm65 S.isHeavy alphas hAlpha B_sup hdetS 1 le_rfl (by omega) (hs_pos 1) 0
        have hZ1_ub : ZFn 1 ≤ ((Real.sqrt 2 * s0_real) ^ m / ((2 : ℝ) ^ (m - d1.loBits) * |B_sup.det|)) * (1 + em1s1R) := by
          have h := hsmZ1.2.2; simp only [add_zero] at h
          have hB1 : ((2 ^ (towerLevelDesc m S.isHeavy 1).cShift : Nat) : ℝ) • B_sup = B_sup := hBlvl1_eq
          rw [hB1] at h
          have heq_e : dualGaussianMassNonzero B_sup (sFn 1) +
              cycleExtraDualMass B_sup M1 (m - d1.loBits) (sFn 1) = em1s1R := by
            dsimp only [em1s1R]; rw [hBlvl1_eq]
          rw [heq_e] at h
          rw [← hs1_r]
          exact h
        have hrhoG_le := primal_B_norm_to_B_sup_sum_le hm1' hpv_pos xs B_norm hdet1 U hU hs0_pos isShort hshort
        have hsum_short : Summable (fun z : Fin m → ℤ => if isShort z = true then gaussianRho s0_real (emb z) else 0) :=
          Summable.of_nonneg_of_le (fun _ => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
            (fun _ => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
            (show Summable _ from by simpa only [add_zero] using summable_latticeGaussian B_sup hdetS hs0_pos 0)
        have hlb := lvl1_S_ideal_lower_bound (m := m) (a1 := (cfg.desc 1).a) (lvlMem1 := towerLvlMem m S.isHeavy alphas 2) (isShort := isShort)
          emb hemb_add hemb_two
          (fun c => towerLvlMem_rep m hm40 hm65 S.isHeavy alphas hAlpha 1 le_rfl (by omega) c)
          (towerCoset cfg 1) (fun w => towerCoset_lt hValid le_rfl (by change 1 ≤ towerLevels S.isHeavy; omega) w)
          (fun c u => by
            have h := towerLvlMem_shift_preserves hm40 hm65 le_rfl (by omega)
              (towerLvlMem_rep_mem hm40 hm65 hAlpha le_rfl (by omega) c)
              (show towerLvlMem m S.isHeavy alphas 1 u from by
                unfold towerLvlMem; simp only [show ¬(towerLevels S.isHeavy < 1) by omega, show ¬(2 ≤ 1) by decide, ↓reduceIte])
            exact ⟨h.1, by unfold towerCoset; dsimp only [cfg, mkTowerConfig]; rw [h.2]; exact towerLvlMem_rep_cos hm40 hm65 hAlpha le_rfl (by omega) c⟩)
          (fun c w hw hcos => by
            obtain ⟨u, hu, huniq⟩ := towerLvlMem_cos_rep hm40 hm65 hAlpha le_rfl (by omega) c hw hcos
            exact ⟨u.val, hu, fun v hv => congrArg Subtype.val (huniq ⟨v, by unfold towerLvlMem; simp only [show ¬(towerLevels S.isHeavy < 1) by omega, show ¬(2 ≤ 1) by decide, ↓reduceIte]⟩ hv)⟩)
          (fun _ _ hu hv => towerLvlMem_sub hm40 hm65 hu hv)
          (fun z => towerLvlMem_two_mul hm40 hm65 le_rfl (by omega) (show towerLvlMem m S.isHeavy alphas 1 z from by unfold towerLvlMem; simp only [show ¬(towerLevels S.isHeavy < 1) by omega, show ¬(2 ≤ 1) by decide, ↓reduceIte]))
          hs0_pos (abs_pos.mpr hdetS) (mul_pos (by positivity) (abs_pos.mpr hdetS))
          (hZ_pos 1 (by change 1 ≤ towerLevels S.isHeavy; omega))
          heden1_le_nat.1 heden2_lt1.le hem1s1_le_nat.1 hrhoG_nn
          (by
            have h := (hZ_sum 1 (by change 1 ≤ towerLevels S.isHeavy; omega)).summable
            rw [hs1_r] at h; exact h)
          hZ1_ub
          (fun c => by simpa only [hs1_r] using (hsmooth_L1_cos c).2.2)
          (fun c => lt_of_lt_of_le (gaussianRho_pos _ _)
            ((show Summable _ from by simpa only [hs1_r] using (hsmooth_L1_cos c).1).le_tsum 0 fun _ _ => (gaussianRho_pos _ _).le))
          (fun z => by
            have hsm := towerLvlMem_shifted_smoothing hm40 hm65 S.isHeavy alphas hAlpha B_sup hdetS 1 le_rfl (by omega) hs0_pos (-emb z)
            have hs2h_eq : sFn 2 / 2 = s0_real := by rw [hs2_half_eq, Nat.cast_one, Real.sqrt_one, one_mul]
            have heden_eq : dualGaussianMassNonzero B_sup s0_real + cycleExtraDualMass B_sup M1 (m - d1.loBits) s0_real = eden2R := by
              dsimp only [eden2R]; rw [hBlvl1_eq, hs2h_eq]
            have hB1 : ((2 ^ (towerLevelDesc m S.isHeavy 1).cShift : Nat) : ℝ) • B_sup = B_sup := hBlvl1_eq
            have h1 : Summable (fun w : {w : Fin m → ℤ // towerLvlMem m S.isHeavy alphas 2 w} => gaussianRho s0_real (emb w.val - emb z)) := by
              simp_rw [sub_eq_add_neg]; exact hsm.1
            have h2 : s0_real ^ m / ((2 : ℝ) ^ (m - d1.loBits) * |B_sup.det|) * (1 - eden2R) ≤
                ∑' w : {w : Fin m → ℤ // towerLvlMem m S.isHeavy alphas 2 w}, gaussianRho s0_real (emb w.val - emb z) := by
              have hlo := hsm.2.1
              rw [hB1, heden_eq] at hlo
              simp_rw [sub_eq_add_neg]; exact hlo
            exact ⟨h1, h2⟩)
          hsum_short hrhoG_le
        have hsum_all := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun c (_ : c ∈ Finset.univ) => hsum_eq_e1 c
        dsimp only at hlb hsum_all
        rw [← hsum_all] at hlb
        exact hlb
      babaiTail := fun _ => Real.sqrt ((86 / 1000 : ℝ) ^ m)
      hbabai_nn := fun _ _ _ => Real.sqrt_nonneg _
      hbabai_tail := fun l hl1 hlL => by
        refine towerLvlMem_babai_tail_le hm40 hm65 S.isHeavy alphas hAlpha B_sup hdetS l hl1 hlL (hs_pos l) (cfg.babai l) ?_
        intro _ v hv
        obtain ⟨hL1, pk, hEnc, _, _⟩ := hbabai_enc l hl1 hlL v hv
        refine ⟨hL1, ?_⟩
        dsimp only [cfg, mkTowerConfig, babai, sTopSq, pFp32, sp, s0Fp32, dp, e]
        rw [hEnc]; rfl }
    exact ⟨G0, rfl, hK_le_K2, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => le_rfl⟩
  obtain ⟨G, hGK2, hGK_le, hGf2, hGalpha, hGA0, hGS, hGqMin2, hGbab⟩ := hG_ex
  -- Assemble the hypotheses of `goodTowerData_miss_le_core` (zero unfolding of `G`!)
  obtain ⟨_, hE_lb⟩ := S.hscale s0_real hs0_bds.1 hs0_bds.2
  have hE_lb' := hE_lb T_hit le_rfl
  dsimp only at hE_lb'
  set f2_c : ℝ := (mulUp (divUp (FP_SCALE + cert.enum2_e9) (FP_SCALE - cert.enum2_e9))
                         (divUp (FP_SCALE + cert.eden2_e9) (FP_SCALE - cert.eden2_e9)) : ℝ) / (FP_SCALE : ℝ)
  have hf2_le_c : f2R ≤ f2_c := by
    have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
    have h1 : (1 + enum2R) / (1 - enum2R) ≤ (divUp (FP_SCALE + cert.enum2_e9) (FP_SCALE - cert.enum2_e9) : ℝ) / (FP_SCALE : ℝ) := by
      have hnum_le : 1 + enum2R ≤ ((FP_SCALE + cert.enum2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) := by
        rw [Nat.cast_add, add_div, div_self hFP.ne', hcert_en2]; linarith only [henum2_le_nat.2]
      have hden_ge : ((FP_SCALE - cert.enum2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) ≤ 1 - enum2R := by
        rw [Nat.cast_sub (by unfold FP_SCALE; omega), sub_div, div_self hFP.ne', hcert_en2]; linarith only [henum2_le_nat.2]
      have hden_pos : (0 : ℝ) < ((FP_SCALE - cert.enum2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) :=
        div_pos (by unfold FP_SCALE; exact_mod_cast (by omega : 0 < 10 ^ 9 - cert.enum2_e9)) hFP
      calc (1 + enum2R) / (1 - enum2R)
          ≤ (((FP_SCALE + cert.enum2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ)) / (((FP_SCALE - cert.enum2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
        _ = ((FP_SCALE + cert.enum2_e9 : Nat) : ℝ) / ((FP_SCALE - cert.enum2_e9 : Nat) : ℝ) := div_div_div_cancel_right₀ hFP.ne' _ _
        _ ≤ _ := divUp_sound (by unfold FP_SCALE; omega)
    have h2 : (1 + eden2R) / (1 - eden2R) ≤ (divUp (FP_SCALE + cert.eden2_e9) (FP_SCALE - cert.eden2_e9) : ℝ) / (FP_SCALE : ℝ) := by
      have hnum_le : 1 + eden2R ≤ ((FP_SCALE + cert.eden2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) := by
        rw [Nat.cast_add, add_div, div_self hFP.ne', hcert_ed2]; linarith only [heden2_le_nat.2]
      have hden_ge : ((FP_SCALE - cert.eden2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) ≤ 1 - eden2R := by
        rw [Nat.cast_sub (by unfold FP_SCALE; omega), sub_div, div_self hFP.ne', hcert_ed2]; linarith only [heden2_le_nat.2]
      have hden_pos : (0 : ℝ) < ((FP_SCALE - cert.eden2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) :=
        div_pos (by unfold FP_SCALE; exact_mod_cast (by omega : 0 < 10 ^ 9 - cert.eden2_e9)) hFP
      calc (1 + eden2R) / (1 - eden2R)
          ≤ (((FP_SCALE + cert.eden2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ)) / (((FP_SCALE - cert.eden2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
        _ = ((FP_SCALE + cert.eden2_e9 : Nat) : ℝ) / ((FP_SCALE - cert.eden2_e9 : Nat) : ℝ) := div_div_div_cancel_right₀ hFP.ne' _ _
        _ ≤ _ := divUp_sound (by unfold FP_SCALE; omega)
    exact (mul_le_mul h1 h2 (div_nonneg (by linarith only [heden2_le_nat.1]) (by linarith only [heden2_lt1])) (by unfold FP_SCALE; positivity)).trans
      (mulUp_sound _ _)
  have hA0_le_c : A0R ≤ ((2 ^ d1.a : Nat) : ℝ) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
      (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ))) := by
    dsimp only [A0R]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hden_pos : (0 : ℝ) < 1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ) := by
      unfold FP_SCALE
      have hR : (cert.eden1_e9 : ℝ) < 600000000 := by exact_mod_cast heden1_lt
      push_cast; linarith only [hR]
    exact div_le_div₀ (by unfold FP_SCALE; positivity)
      (by rw [hcert_em1]; linarith only [hem1s1_le_nat.2]) hden_pos (by rw [hcert_ed1]; linarith only [heden1_le_nat.2])
  have hK2c_ge1 : (1 : ℝ) ≤ (cert.K2_e9 : ℝ) / (FP_SCALE : ℝ) := (hK_ge1 2 le_rfl (by change 2 ≤ towerLevels S.isHeavy; omega)).trans hK2_le_cert
  have halphac_ge1 : (1 : ℝ) ≤ (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) :=
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hK_ge1 2 le_rfl (by change 2 ≤ towerLevels S.isHeavy; omega))) hf2_ge1).trans halpha_le_cert
  have hK1_pos : (0 : ℝ) < (cert.K1_e9 : ℝ) / (FP_SCALE : ℝ) :=
    div_pos (by exact_mod_cast (evalTower1FifoNatParam_ok_fields S.hcert_ok).1) (by unfold FP_SCALE; positivity)
  have hS_num : ((cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ)) * (rhoG / (s0_real ^ m * (e.val : ℝ))) ≤
      S_idealR / (KFn 2 ^ 3 * f2R) ^ 2 := by
    have hrew : S_idealR / (KFn 2 ^ 3 * f2R) ^ 2 =
        ((1 / KspanR ^ 2) * (1 - eden2R) / ((1 + eden1R) * (1 + em1s1R))) * (rhoG / (s0_real ^ m * (e.val : ℝ))) := by
      dsimp only [S_idealR, KspanR]; rw [hdetS_abs]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right hL0_le (div_nonneg hrhoG_nn (mul_pos (pow_pos hs0_pos m) hpvR_pos).le)
  have heden2_warm : eden2R ≤ (if S.isHeavy then 826 / 10000 else 743 / 10000) + (warmupT2Up10k m S.isHeavy : ℝ) / 10000 := by
    have hefc3_bound : dualGaussianMassNonzero B_sup s0_real ≤ if S.isHeavy then 826 / 10000 else 743 / 10000 := by
      have hK3_1 : 1 ≤ KFn 3 := hK_ge1 3 (by decide) (by change 3 ≤ towerLevels S.isHeavy; omega)
      have hstep3 := hK_step 3 le_rfl (by change 3 ≤ towerLevels S.isHeavy; omega)
      have he3 := hefc_bds 3 le_rfl (by change 3 ≤ towerLevels S.isHeavy; omega)
      have hfrac_le : (1 + efcFn 3) / (1 - efcFn 3) ≤ KFn 2 := by
        have h1 : (1 + efcFn 3) / (1 - efcFn 3) ≤ KFn 3 ^ 2 * ((1 + efcFn 3) / (1 - efcFn 3)) :=
          le_mul_of_one_le_left (div_nonneg (by linarith only [he3.1]) (by linarith only [he3.2])) (one_le_pow₀ hK3_1)
        exact h1.trans (by simpa only [show 3 - 1 = 2 by decide] using hstep3)
      have hefc3_le : efcFn 3 ≤ if S.isHeavy then 826 / 10000 else 743 / 10000 := by
        have hmul : 1 + efcFn 3 ≤ KFn 2 * (1 - efcFn 3) := (div_le_iff₀ (by linarith only [he3.2])).mp hfrac_le
        cases hH : S.isHeavy <;> simp only [hH, ↓reduceIte, Bool.false_eq_true] at hK2_capR ⊢ <;> nlinarith only [hmul, hK2_capR, he3.2]
      have hdual_le_efc3 : dualGaussianMassNonzero B_sup s0_real ≤ efcFn 3 := by
        dsimp only [efcFn]; rw [dite_eq_left ⟨le_rfl, by change 3 ≤ towerLevels S.isHeavy; omega⟩]
        have hs2_eq : sFn 2 / 2 = s0_real := by rw [hs2_half_eq, Nat.cast_one, Real.sqrt_one, one_mul]
        have hB2_eq : ((2 ^ (towerLevelDesc m S.isHeavy 2).cShift : Nat) : ℝ) • B_sup = B_sup := hBlvl2_eq
        simp only [show 3 - 1 = 2 by decide, hs2_eq, hB2_eq]
        exact le_add_of_nonneg_right (cycleExtraDualMass_nonneg _ _ _ _)
      exact hdual_le_efc3.trans hefc3_le
    have hextra_le : cycleExtraDualMass B_lvl1 M1 (m - d1.loBits) (sFn 2 / 2) ≤ (warmupT2Up10k m S.isHeavy : ℝ) / 10000 := by
      have hmem11 : (1, 1) ∈ prim5List S.isHeavy := by cases S.isHeavy <;> decide
      obtain ⟨h0, hlt, hbd⟩ := hGA.2 (1, 1) hmem11
      have hci_lt : d1.cycIdx < (if S.isHeavy then 3 else 2) := by
        have ht := towerLevelDesc_transitions ⟨m - 40, by omega⟩ S.isHeavy ⟨0, by omega⟩
        simpa only [show 40 + (m - 40) = m by omega] using ht.2.2.2.1
      have hci3 : d1.cycIdx < 3 := by cases hH : S.isHeavy <;> simp only [hH, Bool.false_eq_true, ↓reduceIte] at hci_lt <;> omega
      have hM_eq : M1 = s12InvMod2Matrix hm40 hm65 h0 hlt := by
        dsimp only [M1, getM, alphas]; congr 1
        exact congrArg (fun idx => (ps.map (flagPairAlpha m)).getD idx 0) (Nat.mod_eq_of_lt hci3)
      have hs_eq : Real.sqrt ((1 / 4 ^ d1.cShift : Nat) : ℝ) * ((chiNum : ℝ) / 1000) * t_real = sFn 2 / 2 := by
        rw [hd1_cs, pow_zero, Nat.div_one, Nat.cast_one, Real.sqrt_one, one_mul, ← hs0_eq_chi, hs2_half_eq, Nat.cast_one, Real.sqrt_one, one_mul]
      rw [hBlvl1_eq, hM_eq, ← hs_eq]
      exact hbd.trans (primEValNat_1_1_le_warmupT2Up10k hm40 hm65 S.isHeavy S.he0_le)
    dsimp only [eden2R]; rw [hBlvl1_eq]
    have hs2_eq : sFn 2 / 2 = s0_real := by rw [hs2_half_eq, Nat.cast_one, Real.sqrt_one, one_mul]
    rw [hs2_eq]
    exact add_le_add hefc3_bound (by simpa only [hBlvl1_eq, hs2_eq] using hextra_le)
  have hcalls_tcap : maxTowerRunKleinCalls m S.isHeavy sched.1 sched.2 ≤ (dimParams m).tCap := by
    have hsw : maxTowerRunKleinCalls m S.isHeavy sched.1 sched.2 ≤ sweepMaxKleinCalls m := by
      unfold sweepMaxKleinCalls maxPhaseKleinCalls; dsimp only
      rcases S.hactive with ⟨hF, hT, h2s, h7, hlt⟩ | ⟨hF, hF2, hlt⟩ | ⟨hT, hF2, hge, hlt⟩
      · simp only [hF, h2s, ↓reduceIte]
        have h1 := Finset.single_le_sum (f := fun i => 18 * maxTowerRunKleinCalls m false
          (phaseN1Sched m false true (7 + i)).1 (phaseN1Sched m false true (7 + i)).2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show S.pIdx - 7 < (dimParams m).nScaleAPrimes - 7 by omega))
        have heq : phaseN1Sched m false true (7 + (S.pIdx - 7)) = sched := by
          rw [show 7 + (S.pIdx - 7) = S.pIdx by omega]; dsimp only [sched]; rw [hF, hT]; rfl
        rw [heq] at h1; omega
      · have h1 := Finset.single_le_sum (f := fun i => 18 * maxTowerRunKleinCalls m false
          (phaseN1Sched m false false (0 + i)).1 (phaseN1Sched m false false (0 + i)).2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
        have heq : phaseN1Sched m false false (0 + S.pIdx) = sched := by
          rw [Nat.zero_add]; dsimp only [sched]; rw [hF, hF2]; rfl
        rw [heq] at h1; rw [hF]; omega
      · have h1 := Finset.single_le_sum (f := fun i => 18 * maxTowerRunKleinCalls m true
          (phaseN1Sched m true false ((dimParams m).nLightPrimes + i)).1 (phaseN1Sched m true false ((dimParams m).nLightPrimes + i)).2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show S.pIdx - (dimParams m).nLightPrimes < (dimParams m).jMax - (dimParams m).nLightPrimes by omega))
        have heq : phaseN1Sched m true false ((dimParams m).nLightPrimes + (S.pIdx - (dimParams m).nLightPrimes)) = sched := by
          rw [show (dimParams m).nLightPrimes + (S.pIdx - (dimParams m).nLightPrimes) = S.pIdx by omega]; dsimp only [sched]; rw [hT, hF2]; rfl
        rw [heq] at h1; rw [hT]; omega
    have hcap := sweepMaxKleinCalls_le_tCap ⟨m - 40, by omega⟩
    simp only [show 40 + (m - 40) = m by omega] at hcap
    have hle1 : sweepMaxKleinCalls m ≤ m * sweepMaxKleinCalls m := Nat.le_mul_of_pos_left _ hm1'
    have hle2 : m * sweepMaxKleinCalls m ≤ (63 * (m * sweepMaxKleinCalls m)) / 2 := by omega
    omega
  have hK2_cert_eq : (cert.K2_e9 : ℝ) / (FP_SCALE : ℝ) =
      ((evalTower1FifoNatParam cfg.m (if S.isHeavy then [4, 4, 5] else [5, 6])
        (if S.isHeavy then [3, 1, 1] else [4, 1]) (if S.isHeavy then aHeavy1Fifo cfg.m else aLight1Fifo cfg.m)
        (if S.isHeavy then chiHeavy1Fifo cfg.m else chiLight1Fifo cfg.m) S.e0_e9 S.d2_e9).K2_e9 : ℝ) / (FP_SCALE : ℝ) := by
    change (cert.K2_e9 : ℝ) / (FP_SCALE : ℝ) =
      ((evalTower1FifoNatParam m (if S.isHeavy then [4, 4, 5] else [5, 6])
        (if S.isHeavy then [3, 1, 1] else [4, 1]) (if S.isHeavy then aHeavy1Fifo m else aLight1Fifo m)
        (if S.isHeavy then chiHeavy1Fifo m else chiLight1Fifo m) S.e0_e9 S.d2_e9).K2_e9 : ℝ) / (FP_SCALE : ℝ)
    rfl
  exact goodTowerData_miss_le_core G S rfl rfl rfl hm40 hm65 rfl (by dsimp only [cfg, mkTowerConfig]; cases S.isHeavy <;> rfl) rfl
    (fun _ _ _ => rfl) hN1_eq hN1_le_max hStep1.1
    (towerRunMaxKleinCalls_eq_max (cfg := cfg) rfl rfl rfl rfl rfl (fun _ _ => rfl))
    hschedB.2.2 hcalls_tcap
    (hGK2 ▸ hK2_le_cert) (hGK2 ▸ hK2_capR) hGK_le (hGf2 ▸ hf2_ge1) (hGf2 ▸ hf2_le_c)
    (hGalpha ▸ halpha_le14) hcert_alpha hK1_pos
    (hcert_K1 hK2c_ge1 halphac_ge1) (hGA0 ▸ hA0_le_c) (by unfold FP_SCALE; positivity)
    (div_nonneg hrhoG_nn (mul_pos (pow_pos hs0_pos m) hpvR_pos).le)
    (hGS ▸ hGK2 ▸ hGf2 ▸ hS_num) hE_lb'
    heden2_le_nat.1 heden2_warm hGqMin2 hK2_cert_eq hGbab

-- =====================================================================
-- Section 2: Master Single-Trial Miss Probability Bound (`oneTrialModel_miss_le_spec`)
-- =====================================================================

/-- **Master Single-Trial Miss Probability Bound (`oneTrialModel_miss_le_spec`):**
For ANY `Step0MathData`, `ContractTowerValid`, `Step1OutcomeValid`, and certified `PrimeTrialSpec` `S`,
bounds `Pr{let r ← oneTrialModel ... (B_one + 5)}[r.1 ≠ 1] ≤ ENNReal.ofReal ((S.pm100k : ℝ) / 100000)`! -/
theorem oneTrialModel_miss_le_spec {p k m detSqFp32 : Nat}
    {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ}
    (H : Step0MathData k m detSqFp32 basis B_act D_s0 η_s0)
    (hCV : ContractTowerValid C m detSqFp32)
    (hStep1All : ∀ (isHeavy : Bool) (pIdx s0Fp32 : Nat) (psi : List Nat),
      pIdx < 144 → (isHeavy = false → pIdx < 18) →
      (dimParams m).s0LightFp32 ≤ s0Fp32 → s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28 →
      psi.length = m → (∃ x ∈ psi, x ≠ 0) →
      (∀ x ∈ psi, x < (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val) →
      Step1OutcomeValid (detSqFp32 := detSqFp32) H.hmk B_act isHeavy pIdx s0Fp32 psi
        (C.step1Outcome m isHeavy pIdx s0Fp32 psi))
    (S : PrimeTrialSpec m (normGS B_act H.hmk)) :
    let dp := dimParams m
    let hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 40) H.hm40
    let s0Fp32 := if S.isHeavy then dp.s0HeavyFp32 else if S.isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
    let sched := phaseN1Schedule m S.isHeavy S.isScaleA S.pIdx
    let B_one := chebTickBudget (m * maxTowerRunKleinCalls m S.isHeavy sched.1 sched.2)
    Pr{let r ← oneTrialModel C m hm1 S.isHeavy S.pIdx s0Fp32 detSqFp32 sched.1 sched.2 (B_one + 5)}[r.1 ≠ 1] ≤
      ENNReal.ofReal ((S.pm100k : ℝ) / 100000) := by
  intro dp hm1 s0Fp32 sched B_one
  have hm40 : 40 ≤ m := H.hm40
  have hm65 : m ≤ 65 := le_trans H.hmk H.hk65
  set e := prothPrimeTable.getD S.pIdx ⟨1, 6, 3⟩
  set chiNum : Nat := if S.isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
  set s0_min : ℝ := Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32)
  set t_psi : ℝ := s0_min / ((chiNum : ℝ) / 1000)
  have hpr := dimParams_prime_ranges ⟨m - 40, by omega⟩
  have hs0B := dimParams_s0_bounds ⟨m - 40, by omega⟩
  have hs0G := dimParams_s0_ge_light ⟨m - 40, by omega⟩
  simp only [show 40 + (m - 40) = m by omega] at hpr hs0B hs0G
  have hpIdx_jMax : S.pIdx < dp.jMax := by
    change S.pIdx < (dimParams m).jMax
    rcases S.hactive with ⟨_, _, _, _, hlt⟩ | ⟨_, _, hlt⟩ | ⟨_, _, _, hlt⟩
    · exact lt_of_lt_of_le hlt (by omega)
    · exact lt_of_lt_of_le hlt (by omega)
    · exact hlt
  have hpIdx144 : S.pIdx < 144 := lt_of_lt_of_le hpIdx_jMax hpr.2.2.1
  have hpMode : S.isHeavy = false → S.pIdx < 18 := fun hF => by
    rcases S.hactive with ⟨_, _, _, _, hlt⟩ | ⟨_, _, hlt⟩ | ⟨hT, _, _, _⟩
    · omega
    · omega
    · rw [hT] at hF; cases hF
  have hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32 := by
    rcases S.hactive with ⟨hF, hT, h2s, _, _⟩ | ⟨hF, hF2, _⟩ | ⟨hT, _, _, _⟩
    · dsimp only [s0Fp32]; rw [hF, hT]; exact hs0G.2 h2s
    · dsimp only [s0Fp32]; rw [hF, hF2]; exact le_rfl
    · dsimp only [s0Fp32]; rw [hT]; exact hs0G.1
  have hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28 := by
    rcases S.hactive with ⟨hF, hT, h2s, _, _⟩ | ⟨hF, hF2, _⟩ | ⟨hT, _, _, _⟩
    · dsimp only [s0Fp32]; rw [hF, hT]; exact (hs0B.2.2.2.2 h2s).2
    · dsimp only [s0Fp32]; rw [hF, hF2]; exact hs0B.2.1
    · dsimp only [s0Fp32]; rw [hT]; exact hs0B.2.2.2.1
  have hpv_ge257 : 257 ≤ e.val := by
    have h := prothPrime_active_bounds ⟨m - 40, by omega⟩ ⟨S.pIdx, hpIdx144⟩
    simpa only [show 40 + (m - 40) = m by omega] using h.1
  have hLp_eq : Nat.log2 e.val - 3 + 4 = Nat.log2 e.val + 1 := by
    have h8 : 8 ≤ Nat.log2 e.val := (Nat.le_log2 (by omega)).mpr (by omega : 2 ^ 8 ≤ e.val)
    omega
  have htPsi_ge8 : (8 / 10 : ℝ) ≤ t_psi :=
    tPsi_ge_eight_tenths hm40 hm65 S.isHeavy S.isScaleA (fun hA => by
      rcases S.hactive with ⟨_, _, h2s, _, _⟩ | ⟨_, hF, _⟩ | ⟨_, hF, _, _⟩
      · exact h2s
      · rw [hF] at hA; cases hA
      · rw [hF] at hA; cases hA)
  have hdual_psi : dualGaussianMassNonzero (normGS B_act H.hmk) t_psi ≤
      ((S.cDual_e9 : ℝ) / (FP_SCALE : ℝ)) * (e.val : ℝ) :=
    (S.hscale s0_min le_rfl (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (by positivity))).1
  have hPsiBad : Pr{let o ← drawPsiCoords e.val (Nat.log2 e.val - 3 + 4) m}[
        ¬(match o with | none => False | some xs => GoodPsi H.hmk B_act e.val t_psi ((S.e0_e9 : ℝ) / (FP_SCALE : ℝ)) xs)] ≤
      ENNReal.ofReal ((S.cDual_e9 : ℝ) / (S.e0_e9 : ℝ) + 1 / 10000) := by
    rw [hLp_eq]
    have h1 := prEvent_drawPsi_good_miss_le H hpIdx_jMax
      (t_real := t_psi) (e0 := (S.e0_e9 : ℝ) / (FP_SCALE : ℝ)) (cDual := (S.cDual_e9 : ℝ) / (FP_SCALE : ℝ))
      htPsi_ge8
      (by
        unfold FP_SCALE
        have hR : (10000000 : ℝ) ≤ (S.e0_e9 : ℝ) := by exact_mod_cast S.he0_lo
        push_cast
        linarith only [hR])
      (by unfold FP_SCALE; positivity)
      ((div_le_one (by unfold FP_SCALE; positivity)).mpr (by exact_mod_cast S.hcDual_le))
      hdual_psi
    have hdiv_eq : ((S.cDual_e9 : ℝ) / (FP_SCALE : ℝ)) / ((S.e0_e9 : ℝ) / (FP_SCALE : ℝ)) =
        (S.cDual_e9 : ℝ) / (S.e0_e9 : ℝ) := div_div_div_cancel_right₀ (by unfold FP_SCALE; positivity) _ _
    rw [hdiv_eq] at h1
    refine (le_of_eq (prEvent_congr _ _ _ fun o => ?_)).trans h1
    cases o
    · simp only [not_false_eq_true]
    · rfl
  set ppsi : ℝ := (S.cDual_e9 : ℝ) / (S.e0_e9 : ℝ) + 1 / 10000
  set palpha : ℝ := (S.d2_e9 : ℝ) / (FP_SCALE : ℝ) + 451 / 100000
  set pcond : ℝ := Real.exp (-((S.E1000 : ℝ) / 1000)) + (S.u100k : ℝ) / 100000
  have hppsi_nn : 0 ≤ ppsi := by dsimp only [ppsi]; positivity
  have hpalpha_nn : 0 ≤ palpha := by dsimp only [palpha]; unfold FP_SCALE; positivity
  have hpcond_nn : 0 ≤ pcond := add_nonneg (Real.exp_pos _).le (by positivity)
  have hinner_nn : 0 ≤ min 1 (palpha + (1 - min 1 palpha) * min 1 pcond) :=
    le_min zero_le_one (add_nonneg hpalpha_nn (mul_nonneg (by linarith only [min_le_left 1 palpha]) (le_min zero_le_one hpcond_nn)))
  unfold oneTrialModel; dsimp only
  refine (prEvent_cond_good_le
    (drawPsiCoords e.val (Nat.log2 e.val - 3 + 4) m)
    (fun oxs => match oxs with
      | none => pure (0, B_one + 5)
      | some xs =>
        if ∃ x ∈ xs, x ≠ 0 then
          match C.step1Outcome m S.isHeavy S.pIdx s0Fp32 xs with
          | .hit => pure (1, B_one + 5)
          | .abort => pure (0, B_one + 5)
          | .ready M_b D_b dShift M_k P_k isShort =>
            let nCyc := if S.isHeavy then 3 else 2
            do
              let ps ← drawFlagPairs nCyc
              let alphasList := ps.map fun pr => (pr.1.toNat + pr.2.toNat * 2 ^ 64) % 2 ^ m
              if ∀ c, c < nCyc → alphasList.getD c 0 ≠ 0 then
                let alphas : Fin 3 → Nat := fun c => alphasList.getD c.val 0
                let babai : Nat → Babai2MParams m := fun l =>
                  let d := towerLevelDesc m S.isHeavy l
                  initParams M_b D_b (levelCsSqModel
                    (computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ (Nat.log2 e.val - 3)) s0Fp32 detSqFp32)
                    dShift (towerLevels S.isHeavy) (towerTopShift S.isHeavy) l d.shift)
                let cfg := mkTowerConfig m k S.isHeavy
                  (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
                  sched.1 sched.2 alphas babai M_k P_k
                let r ← towerRunModel cfg hm1 isShort (TowerArenaState.empty m) (B_one + 5)
                pure (if r.1 = 1 then 1 else 0, r.2.2.2)
              else
                pure (0, B_one + 5)
        else pure (0, B_one + 5))
    (fun o => match o with | none => False | some xs => GoodPsi H.hmk B_act e.val t_psi ((S.e0_e9 : ℝ) / (FP_SCALE : ℝ)) xs)
    (fun r => r.1 ≠ 1)
    hppsi_nn hinner_nn hPsiBad ?_).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [min_eq_right (min_le_left 1 _)]
        dsimp only [ppsi, palpha, pcond]; exact S.hpm_bound))
  intro oxs _ hG
  cases oxs with
  | none => exact hG.elim
  | some xs =>
    dsimp only at hG ⊢
    rw [ite_eq_left hG.2.1]
    have hSt1 := hStep1All S.isHeavy S.pIdx s0Fp32 xs hpIdx144 hpMode hs0Lo hs0Hi hG.1 hG.2.1 hG.2.2.1
    cases hOut : C.step1Outcome m S.isHeavy S.pIdx s0Fp32 xs with
    | hit =>
      rw [prEvent_pure]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; exact zero_le
    | abort =>
      rw [hOut] at hSt1; dsimp only [Step1OutcomeValid] at hSt1
      rcases hSt1 with ⟨y, _, hmem, hle⟩
      exact absurd ⟨y, hmem, hle⟩ hG.2.2.2.2
    | ready M_b D_b dShift M_k P_k isShort =>
      rw [hOut] at hSt1
      obtain ⟨_, _, _, _, _, _, U, hKlein, hU, hgsNorm, hs0_bds, hbabai_enc, hshort⟩ := hSt1
      set B_sup : Matrix (Fin m) (Fin m) ℝ :=
        ((1 : ℝ) / (e.val : ℝ)) • (normGS B_act H.hmk * ((superBasisMat m e.val xs * Uᵀ).map Int.cast))
      set s0_real : ℝ := hKlein.s_top / (8 * Real.sqrt 2)
      set t_real : ℝ := s0_real / ((chiNum : ℝ) / 1000)
      have hdet1 : |(normGS B_act H.hmk).det| = 1 := normGS_abs_det_eq_one hm1 H.hmk H.hB_det
      have hdetS : B_sup.det ≠ 0 := B_sup_det_ne_zero hm1 (by omega) xs (normGS B_act H.hmk) hdet1 U hU
      have hvalidChi : ValidChiNum chiNum := by
        cases hH : S.isHeavy
        · simpa only [chiNum, hH, Bool.false_eq_true, ↓reduceIte] using chiLight1Fifo_valid hm40 hm65
        · simpa only [chiNum, hH, ↓reduceIte] using chiHeavy1Fifo_valid hm40 hm65
      have hchiR_pos : (0 : ℝ) < (chiNum : ℝ) / 1000 :=
        div_pos (by exact_mod_cast lt_of_lt_of_le (by decide) (validChiNum_ge_1415 hvalidChi)) (by norm_num)
      have htPsi_pos : 0 < t_psi := lt_of_lt_of_le (by norm_num) htPsi_ge8
      have htPsi_le : t_psi ≤ t_real := div_le_div_of_nonneg_right hs0_bds.1 hchiR_pos.le
      have htReal_pos : 0 < t_real := lt_of_lt_of_le htPsi_pos htPsi_le
      have hdual0 : dualGaussianMassNonzero B_sup t_real ≤ (S.e0_e9 : ℝ) / (FP_SCALE : ℝ) := by
        have hAtPsi : dualGaussianMassNonzero B_sup t_psi ≤ (S.e0_e9 : ℝ) / (FP_SCALE : ℝ) := by
          rw [dualGaussianMassNonzero_B_sup_eq hm1 (by omega) xs (normGS B_act H.hmk) hdet1 U hU]
          exact hG.2.2.2.1
        exact (dualGaussianMassNonzero_anti B_sup hdetS htPsi_pos htPsi_le).trans hAtPsi
      have hFlagBad := prEvent_drawFlagPairs_good_miss_le hm40 hm65 S.isHeavy B_sup hdetS htReal_pos
        hvalidChi S.he0_le S.hd2_pos hdual0
      refine prEvent_cond_good_le
        (drawFlagPairs (if S.isHeavy then 3 else 2))
        (fun ps =>
          let alphasList := ps.map fun pr => (pr.1.toNat + pr.2.toNat * 2 ^ 64) % 2 ^ m
          if ∀ c, c < (if S.isHeavy then 3 else 2) → alphasList.getD c 0 ≠ 0 then
            let alphas : Fin 3 → Nat := fun c => alphasList.getD c.val 0
            let babai : Nat → Babai2MParams m := fun l =>
              let d := towerLevelDesc m S.isHeavy l
              initParams M_b D_b (levelCsSqModel
                (computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ (Nat.log2 e.val - 3)) s0Fp32 detSqFp32)
                dShift (towerLevels S.isHeavy) (towerTopShift S.isHeavy) l d.shift)
            let cfg := mkTowerConfig m k S.isHeavy
              (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
              sched.1 sched.2 alphas babai M_k P_k
            do
              let r ← towerRunModel cfg hm1 isShort (TowerArenaState.empty m) (B_one + 5)
              pure (if r.1 = 1 then 1 else 0, r.2.2.2)
          else pure (0, B_one + 5))
        (GoodAlphas hm40 hm65 S.isHeavy B_sup t_real chiNum S.e0_e9 S.d2_e9)
        (fun r => r.1 ≠ 1)
        hpalpha_nn hpcond_nn hFlagBad ?_
      intro ps hps_supp hGA
      have hpsLen : ps.length = if S.isHeavy then 3 else 2 := mem_support_drawFlagPairs_length hps_supp
      have hNz : ∀ c, c < (if S.isHeavy then 3 else 2) → (ps.map (flagPairAlpha m)).getD c 0 ≠ 0 :=
        fun c hc => (hGA.1 c hc).1.ne'
      dsimp only
      have halpha_eq : (ps.map fun pr => (pr.1.toNat + pr.2.toNat * 2 ^ 64) % 2 ^ m) = ps.map (flagPairAlpha m) := rfl
      rw [halpha_eq, ite_eq_left hNz]
      rw [prEvent_bind_pure_eq]
      dsimp only
      have hpred_eq : ∀ r : Nat × Option (Fin m → Int) × TowerArenaState m × Nat,
          ((if r.1 = 1 then 1 else 0) ≠ 1) ↔ r.1 ≠ 1 := fun r => by
        by_cases h1 : r.1 = 1
        · simp only [h1, ↓reduceIte, ne_eq, not_true_eq_false]
        · simp only [h1, ↓reduceIte, ne_eq, not_false_eq_true, show (0 : Nat) ≠ 1 by decide]
      refine (le_of_eq (prEvent_congr _ _ _ hpred_eq)).trans ?_
      exact good_ready_towerRun_miss_le H hCV S hOut
        (hOut ▸ hStep1All S.isHeavy S.pIdx s0Fp32 xs hpIdx144 hpMode hs0Lo hs0Hi hG.1 hG.2.1 hG.2.2.1)
        rfl hG hpsLen ⟨U, hKlein, hU, hGA, hgsNorm, hs0_bds, hbabai_enc, hshort⟩

end Submission.Tower
