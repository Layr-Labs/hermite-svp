import Submission.Step0.GenFPLLLBridge

/-!
# Pure Determinism Extension for Fixed-Point `0.99-LLL` (`GenFPLLLDet`)

Wraps `GenFPLLLBridge.lllMathContract` with a 100% pure, state-free executable transition
`lllPureRun` over `(B, PSI, MU, D)` so that any execution of `fpLLLRangeCode` on `(B_init, psi_init)`
with `lo = 0`, `hi = m`, `sh2 = 2 * sp`, `trackPsi = 1` terminates in the **unique** pure state
`(isEarly, st_f)` independent of scratch memory, registers, `sb`, `outPtr`, or `image`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Pure Congruence Lemmas (`fpCholRShift`, `srLoopFn`)
-- =====================================================================

theorem fpCholRShift_congr {G1 G2 MU1 MU2 : Nat → Nat → Int} {D1 D2 : Nat → Int}
    {i j : Nat} (hji : j ≤ i)
    (hG : ∀ t ≤ j, G1 i t = G2 i t)
    (hMU : ∀ a < i, ∀ b < a, MU1 a b = MU2 a b)
    (hD : ∀ a < i, D1 a = D2 a) :
    fpCholRShift G1 MU1 D1 i j = fpCholRShift G2 MU2 D2 i j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [fpCholRShift_eq, fpCholRShift_eq, hG j le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj : l < j := Finset.mem_range.mp hl
    have hR := ih l hlj (by omega) (fun t ht => hG t (by omega))
    rw [hR]
    by_cases hlt : j < i
    · rw [ite_eq_left hlt, ite_eq_left hlt, hMU j hlt l hlj]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      unfold fpCholMUShift
      rw [hR, hD l (by omega)]

theorem fpCholMUShift_congr {G1 G2 MU1 MU2 : Nat → Nat → Int} {D1 D2 : Nat → Int}
    {i j : Nat} (hji : j < i)
    (hG : ∀ t ≤ j, G1 i t = G2 i t)
    (hMU : ∀ a < i, ∀ b < a, MU1 a b = MU2 a b)
    (hD : ∀ a < i, D1 a = D2 a) :
    fpCholMUShift G1 MU1 D1 i j = fpCholMUShift G2 MU2 D2 i j := by
  unfold fpCholMUShift
  rw [fpCholRShift_congr (by omega) hG hMU hD, hD j hji]

theorem srStepFn_congr {B1 B2 MU1 MU2 : Nat → Nat → Int} {psi1 psi2 : Nat → Nat}
    {p trackPsi k j : Nat} {st1 st2 : SRState}
    (hB : ∀ c < k, B1 j c = B2 j c)
    (hMU : ∀ l < j, MU1 j l = MU2 j l)
    (hpsi : trackPsi ≠ 0 → psi1 j = psi2 j)
    (hrow : ∀ c < k, st1.row c = st2.row c)
    (hmu : ∀ l ≤ j, st1.muRow l = st2.muRow l)
    (hpi : trackPsi ≠ 0 → st1.psiI = st2.psiI) :
    (∀ c < k, (srStepFn B1 MU1 psi1 p trackPsi j st1).row c =
              (srStepFn B2 MU2 psi2 p trackPsi j st2).row c) ∧
    (∀ l < j, (srStepFn B1 MU1 psi1 p trackPsi j st1).muRow l =
              (srStepFn B2 MU2 psi2 p trackPsi j st2).muRow l) ∧
    (trackPsi ≠ 0 → (srStepFn B1 MU1 psi1 p trackPsi j st1).psiI =
                    (srStepFn B2 MU2 psi2 p trackPsi j st2).psiI) := by
  unfold srStepFn
  dsimp only
  rw [hmu j le_rfl]
  by_cases hq : (st2.muRow j + 2 ^ 383) / 2 ^ 384 = 0
  · rw [ite_eq_left hq, ite_eq_left hq]
    exact ⟨hrow, fun l hl => hmu l (by omega), hpi⟩
  · rw [ite_eq_right hq, ite_eq_right hq]
    refine ⟨fun c hc => by dsimp only; rw [hrow c hc, hB c hc],
            fun l hl => by dsimp only; rw [ite_eq_left hl, ite_eq_left hl, hmu l (by omega), hMU l hl],
            fun htp => by dsimp only; rw [ite_eq_right htp, ite_eq_right htp, hpi htp, hpsi htp]⟩

theorem srLoopFn_congr {B1 B2 MU1 MU2 : Nat → Nat → Int} {psi1 psi2 : Nat → Nat}
    {p trackPsi k rem : Nat} {st1 st2 : SRState}
    (hB : ∀ r < rem, ∀ c < k, B1 r c = B2 r c)
    (hMU : ∀ a < rem, ∀ b < a, MU1 a b = MU2 a b)
    (hpsi : trackPsi ≠ 0 → ∀ r < rem, psi1 r = psi2 r)
    (hrow : ∀ c < k, st1.row c = st2.row c)
    (hmu : ∀ l < rem, st1.muRow l = st2.muRow l)
    (hpi : trackPsi ≠ 0 → st1.psiI = st2.psiI) :
    (∀ c < k, (srLoopFn B1 MU1 psi1 p trackPsi rem st1).row c =
              (srLoopFn B2 MU2 psi2 p trackPsi rem st2).row c) ∧
    (trackPsi ≠ 0 → (srLoopFn B1 MU1 psi1 p trackPsi rem st1).psiI =
                    (srLoopFn B2 MU2 psi2 p trackPsi rem st2).psiI) := by
  induction rem generalizing st1 st2 with
  | zero => exact ⟨hrow, hpi⟩
  | succ rem ih =>
    have hstep := srStepFn_congr (j := rem) (k := k) (p := p) (trackPsi := trackPsi)
      (hB rem (by omega)) (hMU rem (by omega)) (fun htp => hpsi htp rem (by omega))
      hrow (fun l hl => hmu l (by omega)) hpi
    exact ih (fun r hr => hB r (by omega)) (fun a ha => hMU a (by omega))
      (fun htp r hr => hpsi htp r (by omega)) hstep.1 hstep.2.1 hstep.2.2

-- =====================================================================
-- Section 2: Pure Fixed-Point LLL State Machine
-- =====================================================================

/-- Pure abstract state of `fpLLLRangeCode`: `(B, PSI, MU, D)`. -/
structure LLLPureState (k : Nat) where
  B   : Fin k → Fin k → Int
  PSI : Nat → Nat
  MU  : Nat → Nat → Int
  D   : Nat → Int

/-- Pure execution status of `fpLLLRangeCode`. -/
inductive LLLPureRes (k : Nat) where
  | running (i : Nat) (st : LLLPureState k)
  | done (isEarly : Bool) (st : LLLPureState k)

/-- Exact pure shifted Gram matrix of `B` at shift `sh2`. -/
def lllPureGram {k : Nat} (B : Fin k → Fin k → Int) (sh2 : Nat) (a b : Nat) : Int :=
  if ha : a < k then if hb : b < k then gramMat B ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ (384 - sh2) else 0 else 0

/-- Exact single pure iteration of `fpLLLRangeCode` at index `i`. -/
def lllPureStep {k : Nat} (lo sh2 trackPsi p : Nat) (i : Nat) (st : LLLPureState k) : LLLPureRes k :=
  let G0 := lllPureGram st.B sh2
  let Bmat : Nat → Nat → Int := fun r c =>
    if hr : r < k then if hc : c < k then st.B ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0
  let sr0 : SRState :=
    { row := fun c => Bmat i c, muRow := fun l => fpCholMUShift G0 st.MU st.D i l, psiI := st.PSI i }
  let srF := if i = 0 then sr0 else srLoopFn Bmat st.MU st.PSI p trackPsi i sr0
  let B1 : Fin k → Fin k → Int := fun r c => if r.val = i then srF.row c.val else st.B r c
  let PSI1 : Nat → Nat := fun r => if r = i ∧ trackPsi ≠ 0 then srF.psiI else st.PSI r
  let G1 := lllPureGram B1 sh2
  let mv := fpCholMUShift G1 st.MU st.D i (i - 1)
  let dv := st.D (i - 1)
  let rv := fpCholRShift G1 st.MU st.D i i
  let swapCond : Prop := 100 * (rv + (((mv * mv) / (2 : Int) ^ 384) * dv) / (2 : Int) ^ 384) < 99 * dv
  if lo < i ∧ swapCond then
    let B_sw : Fin k → Fin k → Int :=
      if h1 : i - 1 < k then if h2 : i < k then rowSwap B1 ⟨i - 1, h1⟩ ⟨i, h2⟩ else B1 else B1
    let PSI_sw : Nat → Nat := fun r =>
      if trackPsi ≠ 0 then
        if r = i - 1 then PSI1 i else if r = i then PSI1 (i - 1) else PSI1 r
      else PSI1 r
    .running (i - 1) { B := B_sw, PSI := PSI_sw, MU := st.MU, D := st.D }
  else
    let MU_st : Nat → Nat → Int := fun a b =>
      if a = i ∧ b < i then fpCholMUShift G1 st.MU st.D i b else st.MU a b
    let D_st : Nat → Int := fun a => if a = i then rv else st.D a
    let st_st : LLLPureState k := { B := B1, PSI := PSI1, MU := MU_st, D := D_st }
    if i = 0 ∧ trackPsi ≠ 0 ∧ rv < (2 : Int) ^ 384 then .done true st_st
    else .running (i + 1) st_st

/-- Pure fuel-indexed execution of `fpLLLRangeCode` (`.done` is absorbing!). -/
def lllPureRun {k : Nat} (lo hi sh2 trackPsi p : Nat) : Nat → LLLPureRes k → LLLPureRes k
  | 0, r => r
  | n + 1, .done e st => .done e st
  | n + 1, .running i st =>
    lllPureRun lo hi sh2 trackPsi p n
      (if i < hi then lllPureStep lo sh2 trackPsi p i st else .done false st)

theorem lllPureRun_done {k : Nat} (lo hi sh2 trackPsi p n : Nat) (e : Bool) (st : LLLPureState k) :
    lllPureRun lo hi sh2 trackPsi p n (.done e st) = .done e st := by
  cases n <;> rfl

theorem lllPureRun_add {k : Nat} (lo hi sh2 trackPsi p a b : Nat) (r : LLLPureRes k) :
    lllPureRun lo hi sh2 trackPsi p (a + b) r =
      lllPureRun lo hi sh2 trackPsi p b (lllPureRun lo hi sh2 trackPsi p a r) := by
  induction a generalizing r with
  | zero => simp only [Nat.zero_add, lllPureRun]
  | succ a ih =>
    rw [Nat.succ_add]
    cases r with
    | done e st => simp only [lllPureRun, lllPureRun_done]
    | running i st => exact ih _

theorem lllPureRun_done_unique {k : Nat} {lo hi sh2 trackPsi p n1 n2 : Nat}
    {r0 : LLLPureRes k} {e1 e2 : Bool} {st1 st2 : LLLPureState k}
    (h1 : lllPureRun lo hi sh2 trackPsi p n1 r0 = .done e1 st1)
    (h2 : lllPureRun lo hi sh2 trackPsi p n2 r0 = .done e2 st2) :
    e1 = e2 ∧ st1 = st2 := by
  rcases Nat.le_total n1 n2 with hle | hle
  · have h := lllPureRun_add lo hi sh2 trackPsi p n1 (n2 - n1) r0
    rw [Nat.add_sub_of_le hle, h1, h2, lllPureRun_done] at h
    exact ⟨LLLPureRes.done.inj h |>.1.symm, LLLPureRes.done.inj h |>.2.symm⟩
  · have h := lllPureRun_add lo hi sh2 trackPsi p n2 (n1 - n2) r0
    rw [Nat.add_sub_of_le hle, h1, h2, lllPureRun_done] at h
    exact ⟨LLLPureRes.done.inj h |>.1, LLLPureRes.done.inj h |>.2⟩

-- =====================================================================
-- Section 3: RV64IM State ↔ Pure State Simulation Contract
-- =====================================================================

/-- Exact state-to-pure correspondence on `(B, PSI, MU[0..i), D[0..i))`. -/
def LLLMatchesPure {k : Nat} (sb m trackPsi : Nat) (B_init : Fin k → Fin k → Int)
    (i : Nat) (st : LLLPureState k) (s : State) : Prop :=
  stateToMat sb m B_init s = st.B ∧
  (trackPsi ≠ 0 → ∀ r < m, getU s (psiEntryAddr sb r) 4 = st.PSI r) ∧
  (∀ a < i, ∀ b < a, getS s (muTriAddr sb a b) 7 = st.MU a b) ∧
  (∀ a < i, getS s (dEntryAddr sb a) 14 = st.D a)

theorem lllMatchesPure_of_mem_eq {k : Nat} {sb m trackPsi i : Nat}
    {B_init : Fin k → Fin k → Int} {st : LLLPureState k} {s1 s2 : State}
    (hm : s1.mem = s2.mem) (h : LLLMatchesPure sb m trackPsi B_init i st s1) :
    LLLMatchesPure sb m trackPsi B_init i st s2 := by
  have hrd : ∀ a, rdW s2 a = rdW s1 a := fun a => by unfold rdW MachineState.getMem; rw [hm]
  refine ⟨?_, fun htp r hr => (getU_congr fun _ _ => hrd _).trans (h.2.1 htp r hr),
    fun a ha b hb => (getS_congr fun _ _ => hrd _).trans (h.2.2.1 a ha b hb),
    fun a ha => (getS_congr fun _ _ => hrd _).trans (h.2.2.2 a ha)⟩
  rw [← h.1]; funext r c; dsimp only [stateToMat]; split_ifs
  · exact getS_congr fun _ _ => hrd _
  · rfl

theorem lllMatchesPure_congr {k : Nat} {sb m trackPsi i : Nat}
    {B_init : Fin k → Fin k → Int} {st : LLLPureState k} {s1 s2 : State}
    (hB : ∀ r < m, ∀ c < k, getS s2 (bEntryAddr sb k r c) 4 = getS s1 (bEntryAddr sb k r c) 4)
    (hPsi : trackPsi ≠ 0 → ∀ r < m, getU s2 (psiEntryAddr sb r) 4 = getU s1 (psiEntryAddr sb r) 4)
    (hMu : ∀ a < i, ∀ b < a, getS s2 (muTriAddr sb a b) 7 = getS s1 (muTriAddr sb a b) 7)
    (hD : ∀ a < i, getS s2 (dEntryAddr sb a) 14 = getS s1 (dEntryAddr sb a) 14)
    (h : LLLMatchesPure sb m trackPsi B_init i st s1) :
    LLLMatchesPure sb m trackPsi B_init i st s2 := by
  refine ⟨?_, fun htp r hr => (hPsi htp r hr).trans (h.2.1 htp r hr),
    fun a ha b hb => (hMu a ha b hb).trans (h.2.2.1 a ha b hb),
    fun a ha => (hD a ha).trans (h.2.2.2 a ha)⟩
  rw [← h.1]; funext r c; dsimp only [stateToMat]; split_ifs with hr
  · exact hB r.val hr c.val c.isLt
  · rfl

/-- Deterministic wrapper around `GenFPLLLBridge.lllMathContract` tracking exact `lllPureRun`. -/
noncomputable def lllMathDetContract {regions : MemoryRegions} {image : Image}
    {k : Nat} {sb m lo hi sh2 trackPsi p : Nat}
    {B_init : Fin k → Fin k → Int} {psi_init : Nat → Nat}
    {M_sq S1 G_sqrt L_lo_sq : ℚ} {G : Nat → ℚ}
    (mem : Step0Mem regions image sb)
    (P : LLLMathParams m lo hi sh2 trackPsi p B_init M_sq S1 G_sqrt L_lo_sq G)
    (st0 : LLLPureState k) :
    LLLLoopContract sb k lo hi sh2 trackPsi :=
  let C0 := lllMathContract mem P (psi_init := psi_init)
  { Inv := fun i s =>
      C0.Inv i s ∧ ∃ n st,
        lllPureRun lo hi sh2 trackPsi p n (.running lo st0) = .running i st ∧
        LLLMatchesPure sb m trackPsi B_init i st s
    pot := C0.pot
    Early := fun s =>
      C0.Early s ∧ ∃ n st,
        lllPureRun lo hi sh2 trackPsi p n (.running lo st0) = .done true st ∧
        LLLMatchesPure sb m trackPsi B_init 1 st s
    step_valid := by
      intro i s hloi hihi ⟨hInv0, n, st, hrun_n, hmatch⟩
      have hk1 := P.hk1; have hk65 := P.hk65; have hhi_m := P.hhi_m; have hm_k := P.hm_k
      have hsb_lt := mem.hsb_lt
      have hik : i < k := by omega
      have him : i < m := by omega
      obtain ⟨G0, MU0, D0, hG0, hMU0, hD0, hD0_pos, hG0_fit, hT0_fit, hP0_fit, hM0_fit, hcont0⟩ :=
        C0.step_valid i s hloi hihi hInv0
      refine ⟨G0, MU0, D0, hG0, hMU0, hD0, hD0_pos, hG0_fit, hT0_fit, hP0_fit, hM0_fit, ?_⟩
      intro s_c0 hme_c0 hmu_c0
      obtain ⟨Bmat, psi0, p0, sr0, hB_c0, hp_c0, hsr0_row, hsr0_mu, hsr0_psi, hfit_sr, hcont_sr⟩ :=
        hcont0 s_c0 hme_c0 hmu_c0
      refine ⟨Bmat, psi0, p0, sr0, hB_c0, hp_c0, hsr0_row, hsr0_mu, hsr0_psi, hfit_sr, ?_⟩
      intro s_sr hs_i0 hs_i1
      obtain ⟨G1, hG1, hG1_fit, hT1_fit, hP1_fit, hM1_fit, hcont_c1⟩ := hcont_sr s_sr hs_i0 hs_i1
      -- Identify pure G0, srF, B1, PSI1, G1 with the concrete step values
      have hMU0_st : ∀ a < i, ∀ b < a, MU0 a b = st.MU a b := fun a ha b hb =>
        (hMU0 a ha b hb).symm.trans (hmatch.2.2.1 a ha b hb)
      have hD0_st : ∀ a < i, D0 a = st.D a := fun a ha =>
        (hD0 a ha).symm.trans (hmatch.2.2.2 a ha)
      have hG0_st : ∀ j < i, G0 i j = lllPureGram st.B sh2 i j := fun j hj => by
        rw [hG0 j hj, stateToMat_gram_eq him (by omega) hm_k, hmatch.1]
        unfold lllPureGram; simp only [hik, show j < k by omega, ↓reduceDIte]
      have hp0_eq : trackPsi ≠ 0 → p0 = p := fun htp => by
        have hp_c0_val := (hp_c0 htp).2.2.1
        have hp_s_val := (hInv0.2.2.2.2.2.2.2 htp).2.2.1
        have hp_eq : getU s_c0 (sb + OFF_P_LIMBS) 4 = getU s (sb + OFF_P_LIMBS) 4 :=
          getU_congr fun w hw => hme_c0.rdW_eq (by unfold OFF_P_LIMBS; omega) (by
            unfold CholMod OFF_P_LIMBS OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        rw [← hp_c0_val, hp_eq, hp_s_val]
      let BmatP : Nat → Nat → Int := fun r c =>
        if hr : r < k then if hc : c < k then st.B ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0
      let sr0P : SRState :=
        { row := fun c => BmatP i c
        , muRow := fun l => fpCholMUShift (lllPureGram st.B sh2) st.MU st.D i l
        , psiI := st.PSI i }
      let srFP := if i = 0 then sr0P else srLoopFn BmatP st.MU st.PSI p trackPsi i sr0P
      let B1P : Fin k → Fin k → Int := fun r c => if r.val = i then srFP.row c.val else st.B r c
      let PSI1P : Nat → Nat := fun r => if r = i ∧ trackPsi ≠ 0 then srFP.psiI else st.PSI r
      have hB1_sr : stateToMat sb m B_init s_sr = B1P := by
        funext r c
        by_cases hi0 : i = 0
        · rw [hs_i0 hi0, hmatch.1]
          dsimp only [B1P, srFP]; rw [ite_eq_left hi0]
          split_ifs with hr
          · dsimp only [sr0P, BmatP]
            rw [dif_pos hik, dif_pos c.isLt, show (⟨i, hik⟩ : Fin k) = r from Fin.ext hr.symm]
          · rfl
        · obtain ⟨hme_sr, hB_row_sr, _⟩ := hs_i1 (by omega)
          have hBmat_eq : ∀ r0 ≤ i, ∀ c0 < k, Bmat r0 c0 = BmatP r0 c0 := fun r0 hr0 c0 hc0 => by
            have hmul : r0 * k + c0 < 65 * 65 := by
              have := Nat.mul_le_mul (show r0 ≤ 64 by omega) hk65; omega
            have h1 : getS s_c0 (bEntryAddr sb k r0 c0) 4 = getS s (bEntryAddr sb k r0 c0) 4 :=
              getS_congr fun w hw => hme_c0.rdW_eq (by unfold bEntryAddr OFF_PB0; omega)
                (by unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            have h2 := congrFun (congrFun hmatch.1 ⟨r0, by omega⟩) ⟨c0, hc0⟩
            dsimp only [stateToMat] at h2; rw [ite_eq_left (by omega)] at h2
            rw [← hB_c0 r0 hr0 c0 hc0, h1, h2]
            dsimp only [BmatP]; rw [dif_pos (by omega), dif_pos hc0]
          have hpsi0_eq : trackPsi ≠ 0 → ∀ r0 ≤ i, psi0 r0 = st.PSI r0 := fun htp r0 hr0 => by
            have h1 : getU s_c0 (psiEntryAddr sb r0) 4 = getU s (psiEntryAddr sb r0) 4 :=
              getU_congr fun w hw => hme_c0.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega)
                (by unfold CholMod psiEntryAddr OFF_PSI_ARR OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            rw [← ((hp_c0 htp).2.2.2 r0 hr0).2, h1, hmatch.2.1 htp r0 (by omega)]
          have hsr_eq : (∀ c0 < k, (srLoopFn Bmat MU0 psi0 p0 trackPsi i sr0).row c0 = srFP.row c0) ∧
              (trackPsi ≠ 0 → (srLoopFn Bmat MU0 psi0 p0 trackPsi i sr0).psiI = srFP.psiI) := by
            dsimp only [srFP]; rw [ite_eq_right hi0]
            have hloop := srLoopFn_congr (k := k) (rem := i) (p := p) (trackPsi := trackPsi)
              (B1 := Bmat) (B2 := BmatP) (MU1 := MU0) (MU2 := st.MU) (psi1 := psi0) (psi2 := st.PSI)
              (st1 := sr0) (st2 := sr0P)
              (fun r0 hr0 c0 hc0 => hBmat_eq r0 (by omega) c0 hc0) hMU0_st
              (fun htp r0 hr0 => hpsi0_eq htp r0 (by omega))
              (fun c0 hc0 => (hsr0_row c0 hc0).trans (hBmat_eq i le_rfl c0 hc0))
              (fun l hl => (hsr0_mu l hl).trans ((hmu_c0 l hl).trans
                (fpCholMUShift_congr hl (fun t ht => hG0_st t (by omega)) hMU0_st hD0_st)))
              (fun htp => (hsr0_psi htp).trans (hpsi0_eq htp i le_rfl))
            by_cases htp : trackPsi = 0
            · subst htp
              have hp_irrel : ∀ rem stA,
                  srLoopFn Bmat MU0 psi0 p0 0 rem stA = srLoopFn Bmat MU0 psi0 p 0 rem stA := by
                intro rem; induction rem with
                | zero => intro _; rfl
                | succ rem ih =>
                  intro stA; simp only [srLoopFn, srStepFn, ↓reduceIte]; exact ih _
              rw [hp_irrel]
              exact ⟨hloop.1, fun h => absurd rfl h⟩
            · rw [hp0_eq htp]; exact hloop
          by_cases hrm : r.val < m
          · dsimp only [stateToMat, B1P]; rw [ite_eq_left hrm]
            by_cases hri : r.val = i
            · rw [ite_eq_left hri, hri, hB_row_sr c.val c.isLt, hsr_eq.1 c.val c.isLt]
            · rw [ite_eq_right hri]
              have hmul : r.val * k + c.val < 65 * 65 := by
                have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
              have h1 : getS s_sr (bEntryAddr sb k r.val c.val) 4 = getS s_c0 (bEntryAddr sb k r.val c.val) 4 :=
                getS_congr fun w hw => hme_sr.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
                  unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
                  rintro (h|h|h|h|h|⟨_, h⟩) <;> try omega
                  · by_cases hlt : r.val < i
                    · have hm1 := Nat.mul_le_mul_right k (show r.val + 1 ≤ i by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hm1; have := c.isLt; omega
                    · have hm1 := Nat.mul_le_mul_right k (show i + 1 ≤ r.val by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hm1; omega)
              have h2 : getS s_c0 (bEntryAddr sb k r.val c.val) 4 = getS s (bEntryAddr sb k r.val c.val) 4 :=
                getS_congr fun w hw => hme_c0.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
                  unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
              have h3 := congrFun (congrFun hmatch.1 r) c
              dsimp only [stateToMat] at h3; rw [ite_eq_left hrm] at h3
              rw [h1, h2, h3]
          · dsimp only [stateToMat, B1P]; rw [ite_eq_right hrm, ite_eq_right (by omega)]
            have h3 := congrFun (congrFun hmatch.1 r) c
            dsimp only [stateToMat] at h3; rw [ite_eq_right hrm] at h3; exact h3
      have hPSI1_sr : trackPsi ≠ 0 → ∀ r < m, getU s_sr (psiEntryAddr sb r) 4 = PSI1P r := fun htp r hr => by
        by_cases hi0 : i = 0
        · rw [hs_i0 hi0]; dsimp only [PSI1P, srFP]
          rw [ite_eq_left hi0]; split_ifs with hri
          · rw [hri.1]; exact hmatch.2.1 htp i him
          · exact hmatch.2.1 htp r hr
        · obtain ⟨hme_sr, _, hpsi_row_sr⟩ := hs_i1 (by omega)
          have hBmat_eq : ∀ r0 ≤ i, ∀ c0 < k, Bmat r0 c0 = BmatP r0 c0 := fun r0 hr0 c0 hc0 => by
            have hmul : r0 * k + c0 < 65 * 65 := by
              have := Nat.mul_le_mul (show r0 ≤ 64 by omega) hk65; omega
            have h1 : getS s_c0 (bEntryAddr sb k r0 c0) 4 = getS s (bEntryAddr sb k r0 c0) 4 :=
              getS_congr fun w hw => hme_c0.rdW_eq (by unfold bEntryAddr OFF_PB0; omega)
                (by unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            have h2 := congrFun (congrFun hmatch.1 ⟨r0, by omega⟩) ⟨c0, hc0⟩
            dsimp only [stateToMat] at h2; rw [ite_eq_left (by omega)] at h2
            rw [← hB_c0 r0 hr0 c0 hc0, h1, h2]
            dsimp only [BmatP]; rw [dif_pos (by omega), dif_pos hc0]
          have hpsi0_eq : ∀ r0 ≤ i, psi0 r0 = st.PSI r0 := fun r0 hr0 => by
            have h1 : getU s_c0 (psiEntryAddr sb r0) 4 = getU s (psiEntryAddr sb r0) 4 :=
              getU_congr fun w hw => hme_c0.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega)
                (by unfold CholMod psiEntryAddr OFF_PSI_ARR OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            rw [← ((hp_c0 htp).2.2.2 r0 hr0).2, h1, hmatch.2.1 htp r0 (by omega)]
          have hsr_psi : (srLoopFn Bmat MU0 psi0 p0 trackPsi i sr0).psiI = srFP.psiI := by
            dsimp only [srFP]; rw [ite_eq_right hi0, hp0_eq htp]
            exact (srLoopFn_congr (k := k) (rem := i) (p := p) (trackPsi := trackPsi)
              (fun r0 hr0 c0 hc0 => hBmat_eq r0 (by omega) c0 hc0) hMU0_st
              (fun _ r0 hr0 => hpsi0_eq r0 (by omega))
              (fun c0 hc0 => (hsr0_row c0 hc0).trans (hBmat_eq i le_rfl c0 hc0))
              (fun l hl => (hsr0_mu l hl).trans ((hmu_c0 l hl).trans
                (fpCholMUShift_congr hl (fun t ht => hG0_st t (by omega)) hMU0_st hD0_st)))
              (fun _ => (hsr0_psi htp).trans (hpsi0_eq i le_rfl))).2 htp
          dsimp only [PSI1P]
          by_cases hri : r = i
          · rw [ite_eq_left ⟨hri, htp⟩, hri, hpsi_row_sr htp, hsr_psi]
          · rw [ite_eq_right (fun h => hri h.1)]
            have h1 : getU s_sr (psiEntryAddr sb r) 4 = getU s_c0 (psiEntryAddr sb r) 4 :=
              getU_congr fun w hw => hme_sr.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
                unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
                have hi_k : i * k + k ≤ 65 * 65 := by
                  have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
                  rw [Nat.add_mul, Nat.one_mul] at h; exact h
                rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
            have h2 : getU s_c0 (psiEntryAddr sb r) 4 = getU s (psiEntryAddr sb r) 4 :=
              getU_congr fun w hw => hme_c0.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
                unfold CholMod psiEntryAddr OFF_PSI_ARR OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            rw [h1, h2, hmatch.2.1 htp r hr]
      have hMU_sr : ∀ a < i, ∀ b < a, getS s_sr (muTriAddr sb a b) 7 = st.MU a b := fun a ha b hb => by
        by_cases hi0 : i = 0
        · omega
        · obtain ⟨hme_sr, _, _⟩ := hs_i1 (by omega)
          have htri : a * (a - 1) / 2 + b < 2080 := by
            have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
          have hi_k : i * k + k ≤ 65 * 65 := by
            have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
            rw [Nat.add_mul, Nat.one_mul] at h; exact h
          have h1 : getS s_sr (muTriAddr sb a b) 7 = getS s_c0 (muTriAddr sb a b) 7 :=
            getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
              unfold SizeRedMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
              rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
          have h2 : getS s_c0 (muTriAddr sb a b) 7 = getS s (muTriAddr sb a b) 7 :=
            getS_congr fun w hw => hme_c0.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
              unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
          rw [h1, h2, hmatch.2.2.1 a ha b hb]
      have hD_sr : ∀ a < i, getS s_sr (dEntryAddr sb a) 14 = st.D a := fun a ha => by
        by_cases hi0 : i = 0
        · omega
        · obtain ⟨hme_sr, _, _⟩ := hs_i1 (by omega)
          have hi_k : i * k + k ≤ 65 * 65 := by
            have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
            rw [Nat.add_mul, Nat.one_mul] at h; exact h
          have h1 : getS s_sr (dEntryAddr sb a) 14 = getS s_c0 (dEntryAddr sb a) 14 :=
            getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
              unfold SizeRedMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
              rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
          have h2 : getS s_c0 (dEntryAddr sb a) 14 = getS s (dEntryAddr sb a) 14 :=
            getS_congr fun w hw => hme_c0.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
              unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
          rw [h1, h2, hmatch.2.2.2 a ha]
      have hG1_st : ∀ j < i + 1, G1 i j = lllPureGram B1P sh2 i j := fun j hj => by
        rw [hG1 j hj, stateToMat_gram_eq him (by omega) hm_k, hB1_sr]
        unfold lllPureGram; simp only [hik, show j < k by omega, ↓reduceDIte]
      have hR1_eq : fpCholRShift G1 MU0 D0 i i = fpCholRShift (lllPureGram B1P sh2) st.MU st.D i i :=
        fpCholRShift_congr le_rfl (fun t ht => hG1_st t (by omega)) hMU0_st hD0_st
      have hMU1_eq : ∀ j < i, fpCholMUShift G1 MU0 D0 i j = fpCholMUShift (lllPureGram B1P sh2) st.MU st.D i j :=
        fun j hj => fpCholMUShift_congr hj (fun t ht => hG1_st t (by omega)) hMU0_st hD0_st
      refine ⟨G1, hG1, hG1_fit, hT1_fit, hP1_fit, hM1_fit, ?_⟩
      intro s_c1 hme_c1 hR_c1 hMU_c1
      obtain ⟨hlov_fit, hstore_fit, hR0_nn, hsw0, hpa0⟩ := hcont_c1 s_c1 hme_c1 hR_c1 hMU_c1
      have hB1_c1 : stateToMat sb m B_init s_c1 = B1P := by
        rw [← hB1_sr]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
        · have hmul : r.val * k + c.val < 65 * 65 := by
            have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
          exact getS_congr fun w hw => hme_c1.rdW_eq (by unfold bEntryAddr OFF_PB0; omega)
            (by unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        · rfl
      have hPSI1_c1 : trackPsi ≠ 0 → ∀ r < m, getU s_c1 (psiEntryAddr sb r) 4 = PSI1P r := fun htp r hr =>
        (getU_congr fun w hw => hme_c1.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega)
          (by unfold CholMod psiEntryAddr OFF_PSI_ARR OFF_R_ROW OFF_MU OFF_DIVTMP; omega)).trans (hPSI1_sr htp r hr)
      have hMU_c1 : ∀ a < i, ∀ b < a, getS s_c1 (muTriAddr sb a b) 7 = st.MU a b := fun a ha b hb => by
        have htri : a * (a - 1) / 2 + b < 2080 := by
          have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
        exact (getS_congr fun w hw => hme_c1.rdW_eq (by unfold muTriAddr OFF_MU; omega)
          (by unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)).trans (hMU_sr a ha b hb)
      have hD_c1 : ∀ a < i, getS s_c1 (dEntryAddr sb a) 14 = st.D a := fun a ha =>
        (getS_congr fun w hw => hme_c1.rdW_eq (by unfold dEntryAddr OFF_D; omega)
          (by unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)).trans (hD_sr a ha)
      have hstep_n1 : lllPureRun lo hi sh2 trackPsi p (n + 1) (.running lo st0) =
          lllPureStep lo sh2 trackPsi p i st := by
        rw [lllPureRun_add, hrun_n]
        simp only [lllPureRun, hihi, ↓reduceIte]
      refine ⟨hlov_fit, hstore_fit, hR0_nn, ?_, ?_⟩
      · -- Swap branch (`lo < i ∧ swapCond`)
        intro s_sw hlo_lt hsw hme_sw hBsw hpsisw
        obtain ⟨hInv_sw, hpot_sw⟩ := hsw0 s_sw hlo_lt hsw hme_sw hBsw hpsisw
        let B_swP : Fin k → Fin k → Int :=
          if h1 : i - 1 < k then if h2 : i < k then rowSwap B1P ⟨i - 1, h1⟩ ⟨i, h2⟩ else B1P else B1P
        let PSI_swP : Nat → Nat := fun r =>
          if trackPsi ≠ 0 then
            if r = i - 1 then PSI1P i else if r = i then PSI1P (i - 1) else PSI1P r
          else PSI1P r
        let st_swP : LLLPureState k := { B := B_swP, PSI := PSI_swP, MU := st.MU, D := st.D }
        refine ⟨⟨hInv_sw, n + 1, st_swP, ?_, ?_⟩, hpot_sw⟩
        · have hswP : lo < i ∧
              100 * (fpCholRShift (lllPureGram B1P sh2) st.MU st.D i i +
                (((fpCholMUShift (lllPureGram B1P sh2) st.MU st.D i (i - 1) *
                   fpCholMUShift (lllPureGram B1P sh2) st.MU st.D i (i - 1)) / (2 : Int) ^ 384) *
                  st.D (i - 1)) / (2 : Int) ^ 384) < 99 * st.D (i - 1) := by
            rw [← hR1_eq, ← hMU1_eq (i - 1) (by omega), ← hD0_st (i - 1) (by omega)]
            exact ⟨hlo_lt, hsw⟩
          rw [hstep_n1]; unfold lllPureStep; dsimp only
          change (if lo < i ∧ _ then _ else _) = _
          rw [ite_eq_left hswP]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [st_swP, B_swP]; rw [dite_eq_left (by omega : i - 1 < k), dite_eq_left hik]
            funext r c
            by_cases hrm : r.val < m
            · dsimp only [stateToMat]; rw [ite_eq_left hrm]
              by_cases h1 : r.val = i - 1
              · have hr1 : r = ⟨i - 1, by omega⟩ := Fin.ext h1
                rw [hr1, (hBsw c.val c.isLt).1]; dsimp only [rowSwap]; rw [Equiv.swap_apply_left]
                have hc1 := congrFun (congrFun hB1_c1 ⟨i, hik⟩) c
                dsimp only [stateToMat] at hc1; rw [ite_eq_left him] at hc1; exact hc1
              · by_cases h2 : r.val = i
                · have hr2 : r = ⟨i, hik⟩ := Fin.ext h2
                  rw [hr2, (hBsw c.val c.isLt).2]; dsimp only [rowSwap]; rw [Equiv.swap_apply_right]
                  have hc1 := congrFun (congrFun hB1_c1 ⟨i - 1, by omega⟩) c
                  dsimp only [stateToMat] at hc1; rw [ite_eq_left (by omega)] at hc1; exact hc1
                · have hne1 : r ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
                  have hne2 : r ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
                  dsimp only [rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                  have hmul : r.val * k + c.val < 65 * 65 := by
                    have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
                  have heq : getS s_sw (bEntryAddr sb k r.val c.val) 4 = getS s_c1 (bEntryAddr sb k r.val c.val) 4 :=
                    getS_congr fun w hw => hme_sw _ (by unfold bEntryAddr OFF_PB0; omega) (by
                      unfold LovTestMod SwapRowsMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
                      rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> try omega
                      · by_cases hlt : r.val < i - 1
                        · have hm1 := Nat.mul_le_mul_right k (show r.val + 1 ≤ i - 1 by omega)
                          rw [Nat.add_mul, Nat.one_mul] at hm1; have := c.isLt; omega
                        · have hm1 := Nat.mul_le_mul_right k (show i - 1 + 1 ≤ r.val by omega)
                          rw [Nat.add_mul, Nat.one_mul] at hm1; omega
                      · by_cases hlt : r.val < i
                        · have hm1 := Nat.mul_le_mul_right k (show r.val + 1 ≤ i by omega)
                          rw [Nat.add_mul, Nat.one_mul] at hm1; have := c.isLt; omega
                        · have hm1 := Nat.mul_le_mul_right k (show i + 1 ≤ r.val by omega)
                          rw [Nat.add_mul, Nat.one_mul] at hm1; omega)
                  have hc1 := congrFun (congrFun hB1_c1 r) c
                  dsimp only [stateToMat] at hc1; rw [ite_eq_left hrm] at hc1
                  rw [heq, hc1]
            · dsimp only [stateToMat]; rw [ite_eq_right hrm]
              have hne1 : r ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : r ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              have hc1 := congrFun (congrFun hB1_c1 r) c
              dsimp only [stateToMat] at hc1; rw [ite_eq_right hrm] at hc1; exact hc1
          · intro htp r hr
            dsimp only [st_swP, PSI_swP]; rw [ite_eq_left htp]
            by_cases h1 : r = i - 1
            · rw [ite_eq_left h1, h1, (hpsisw htp).1, hPSI1_c1 htp i him]
            · rw [ite_eq_right h1]
              by_cases h2 : r = i
              · rw [ite_eq_left h2, h2, (hpsisw htp).2, hPSI1_c1 htp (i - 1) (by omega)]
              · rw [ite_eq_right h2]
                have hi_k : i * k + k ≤ 65 * 65 := by
                  have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
                  rw [Nat.add_mul, Nat.one_mul] at h; exact h
                have hi1_k : (i - 1) * k + k ≤ 65 * 65 := by
                  have h := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65
                  rw [Nat.add_mul, Nat.one_mul] at h; exact h
                exact (getU_congr fun w hw => hme_sw _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
                  unfold LovTestMod SwapRowsMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
                  rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)).trans (hPSI1_c1 htp r hr)
          · intro a ha b hb
            have htri : a * (a - 1) / 2 + b < 2080 := by
              have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
            have hi_k : i * k + k ≤ 65 * 65 := by
              have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
              rw [Nat.add_mul, Nat.one_mul] at h; exact h
            have hi1_k : (i - 1) * k + k ≤ 65 * 65 := by
              have h := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65
              rw [Nat.add_mul, Nat.one_mul] at h; exact h
            exact (getS_congr fun w hw => hme_sw _ (by unfold muTriAddr OFF_MU; omega) (by
              unfold LovTestMod SwapRowsMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
              rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)).trans (hMU_c1 a (by omega) b hb)
          · intro a ha
            have hi_k : i * k + k ≤ 65 * 65 := by
              have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
              rw [Nat.add_mul, Nat.one_mul] at h; exact h
            have hi1_k : (i - 1) * k + k ≤ 65 * 65 := by
              have h := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65
              rw [Nat.add_mul, Nat.one_mul] at h; exact h
            exact (getS_congr fun w hw => hme_sw _ (by unfold dEntryAddr OFF_D; omega) (by
              unfold LovTestMod SwapRowsMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
              rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)).trans (hD_c1 a (by omega))
      · -- Pass branch (`i = lo ∨ ¬swapCond`)
        intro s_st hpass hme_st hMU_st hD_st
        obtain ⟨hE0, hP0⟩ := hpa0 s_st hpass hme_st hMU_st hD_st
        have hnotSwP : ¬(lo < i ∧
            100 * (fpCholRShift (lllPureGram B1P sh2) st.MU st.D i i +
              (((fpCholMUShift (lllPureGram B1P sh2) st.MU st.D i (i - 1) *
                 fpCholMUShift (lllPureGram B1P sh2) st.MU st.D i (i - 1)) / (2 : Int) ^ 384) *
                st.D (i - 1)) / (2 : Int) ^ 384) < 99 * st.D (i - 1)) := by
          rintro ⟨hlo_lt, hswP⟩
          rw [← hR1_eq, ← hMU1_eq (i - 1) (by omega), ← hD0_st (i - 1) (by omega)] at hswP
          rcases hpass with h | h
          · omega
          · exact h hswP
        let MU_stP : Nat → Nat → Int := fun a b =>
          if a = i ∧ b < i then fpCholMUShift (lllPureGram B1P sh2) st.MU st.D i b else st.MU a b
        let D_stP : Nat → Int := fun a =>
          if a = i then fpCholRShift (lllPureGram B1P sh2) st.MU st.D i i else st.D a
        let st_stP : LLLPureState k := { B := B1P, PSI := PSI1P, MU := MU_stP, D := D_stP }
        have hmatch_st : LLLMatchesPure sb m trackPsi B_init (i + 1) st_stP s_st := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [st_stP]; rw [← hB1_c1]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
            · have hmul : r.val * k + c.val < 65 * 65 := by
                have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
              exact getS_congr fun w hw => hme_st _ (by unfold bEntryAddr OFF_PB0; omega) (by
                unfold LovTestMod StoreRowMod bEntryAddr fpSlotAddr muTriAddr dEntryAddr OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_MU OFF_D
                have hi_tri : i * (i - 1) / 2 + i ≤ 2080 := by
                  have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
                rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)
            · rfl
          · intro htp r hr
            exact (getU_congr fun w hw => hme_st _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
              unfold LovTestMod StoreRowMod psiEntryAddr fpSlotAddr muTriAddr dEntryAddr OFF_PSI_ARR OFF_FP_TB OFF_DIVTMP OFF_MU OFF_D
              have hi_tri : i * (i - 1) / 2 + i ≤ 2080 := by
                have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
              rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)).trans (hPSI1_c1 htp r hr)
          · intro a ha b hb
            dsimp only [st_stP, MU_stP]
            by_cases hai : a = i
            · subst hai; rw [ite_eq_left ⟨rfl, hb⟩, hMU_st b hb, hMU1_eq b hb]
            · rw [ite_eq_right (fun h => hai h.1)]
              have ha_lt : a < i := by omega
              have ha_tri : a * (a - 1) / 2 + b < 2080 := by
                have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
              exact (getS_congr fun w hw => hme_st _ (by unfold muTriAddr OFF_MU; omega) (by
                unfold LovTestMod StoreRowMod fpSlotAddr muTriAddr dEntryAddr OFF_MU OFF_FP_TB OFF_DIVTMP OFF_D
                rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> try omega
                have hlt_idx : a * (a - 1) / 2 + b < i * (i - 1) / 2 + j := by
                  have hle_a : a ≤ i - 1 := by omega
                  have h1 : a * (a - 1) / 2 + b < a * (a - 1) / 2 + a := by omega
                  have h2 : a * (a - 1) / 2 + a = a * (a + 1) / 2 := by
                    rcases a with _ | a'
                    · decide
                    · have hev : 2 ∣ (a' + 1) * a' := (Nat.even_mul_pred_self (a' + 1)).two_dvd
                      obtain ⟨t, ht⟩ := hev
                      have h1' : (a' + 1) * (a' + 2) = 2 * (t + (a' + 1)) := by rw [Nat.mul_add, ht]; ring
                      simpa only [Nat.add_sub_cancel] using
                        (show (a' + 1) * a' / 2 + (a' + 1) = (a' + 1) * (a' + 2) / 2 by
                          rw [ht, h1', Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)])
                  have h3 : a * (a + 1) / 2 ≤ i * (i - 1) / 2 := by
                    have : a * (a + 1) ≤ (i - 1) * i := Nat.mul_le_mul hle_a (by omega)
                    rw [Nat.mul_comm (i - 1) i] at this
                    exact Nat.div_le_div_right this
                  omega
                omega)).trans (hMU_c1 a ha_lt b hb)
          · intro a ha
            dsimp only [st_stP, D_stP]
            by_cases hai : a = i
            · subst hai; rw [ite_eq_left rfl, hD_st, hR1_eq]
            · rw [ite_eq_right hai]
              exact (getS_congr fun w hw => hme_st _ (by unfold dEntryAddr OFF_D; omega) (by
                unfold LovTestMod StoreRowMod fpSlotAddr dEntryAddr muTriAddr OFF_D OFF_FP_TB OFF_DIVTMP OFF_MU
                rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)).trans (hD_c1 a (by omega))
        constructor
        · intro hE
          refine ⟨hE0 hE, n + 1, st_stP, ?_, ?_⟩
          · have hEP : i = 0 ∧ trackPsi ≠ 0 ∧ fpCholRShift (lllPureGram B1P sh2) st.MU st.D i i < (2 : Int) ^ 384 := by
              refine ⟨hE.1, hE.2.1, ?_⟩
              rw [← hR1_eq, ← hD_st, hE.1]; exact hE.2.2
            rw [hstep_n1]; unfold lllPureStep; dsimp only
            change (if lo < i ∧ _ then _ else if i = 0 ∧ trackPsi ≠ 0 ∧ _ then _ else _) = _
            rw [ite_eq_right hnotSwP, ite_eq_left hEP]
          · simpa only [hE.1] using hmatch_st
        · intro hnoE
          obtain ⟨hInv_st, hpot_st⟩ := hP0 hnoE
          refine ⟨⟨hInv_st, n + 1, st_stP, ?_, hmatch_st⟩, hpot_st⟩
          have hnoEP : ¬(i = 0 ∧ trackPsi ≠ 0 ∧ fpCholRShift (lllPureGram B1P sh2) st.MU st.D i i < (2 : Int) ^ 384) := by
            intro hEP; apply hnoE
            refine ⟨hEP.1, hEP.2.1, ?_⟩
            have h0 := hD_st.trans hR1_eq
            rw [← hEP.1, h0]; exact hEP.2.2
          rw [hstep_n1]; unfold lllPureStep; dsimp only
          change (if lo < i ∧ _ then _ else if i = 0 ∧ trackPsi ≠ 0 ∧ _ then _ else _) = _
          rw [ite_eq_right hnotSwP, ite_eq_right hnoEP] }

/-- Initial pure LLL state for `lo = 0` (`MU` and `D` are unused at `i = 0`). -/
def lllPureInit {k : Nat} (B_init : Fin k → Fin k → Int) (psi_init : Nat → Nat) : LLLPureState k :=
  { B := B_init, PSI := psi_init, MU := fun _ _ => 0, D := fun _ => 0 }

/-- Deterministic extension of `fpLLLRange_math_spec` (`lo = 0, hi = m, trackPsi = 1`):
in addition to `LLLMathInv` / `LLLEarlyInv`, guarantees that `sf` matches the unique pure result of
`lllPureRun 0 m sh2 1 p` starting from `lllPureInit B_init psi_init`. -/
theorem fpLLLRange_math_det_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k m sh2 p maxSwaps ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {psi_init : Nat → Nat}
    {M_sq S1 G_sqrt L_lo_sq : ℚ} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (P : LLLMathParams m 0 m sh2 1 p B_init M_sq S1 G_sqrt L_lo_sq G)
    (hB0 : stateToMat sb m B_init s0 = B_init)
    (hpsi0_eq : ∀ r < m, getU s0 (psiEntryAddr sb r) 4 = psi_init r)
    (hchol0 : FPCholeskyInvGen B_init (fun a b => getS s0 (muTriAddr sb a b) 7)
      (fun a => getS s0 (dEntryAddr sb a) 14) 0 384 sh2 (136 / 100) G)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ M_sq)
    (hrow0 : ∀ r (hr : r < m) (hrk : r < k), rowSqS B_init r hrk sh2 ≤ S1 ^ 2)
    (hB190_0 : ∀ r (hr : r < m) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190)
    (hpsi0 : 1 ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU s0 (sb + OFF_P_LIMBS) 4 = p ∧
      PsiInv B_init B_init (fun r => getU s0 (psiEntryAddr sb r) 4) psi_init p m)
    (hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ maxSwaps)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 0)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 m)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 sh2)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 1) :
    let st0 := lllPureInit B_init psi_init
    ∃ sf : State, GuardedRunsLe regions image s0 sf
        ((2 * maxSwaps + m) * LLL_ITER_CYC + 100)
        ((2 * maxSwaps + m) * LLL_ITER_CYC + 100) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k 0 m 1) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      ((sf.getReg .x10 = 0#64 ∧
          LLLMathInv sb m 0 m sh2 1 p B_init psi_init M_sq S1 G m sf ∧
          ∃ n st_f, lllPureRun 0 m sh2 1 p n (.running 0 st0) = .done false st_f ∧
            LLLMatchesPure sb m 1 B_init m st_f sf) ∨
       (sf.getReg .x10 = 1#64 ∧ 1 ≠ 0 ∧
          LLLEarlyInv sb m sh2 p B_init psi_init M_sq sf ∧
          ∃ n st_f, lllPureRun 0 m sh2 1 p n (.running 0 st0) = .done true st_f ∧
            LLLMatchesPure sb m 1 B_init 1 st_f sf)) := by
  intro st0
  have hsb_lt := mem.hsb_lt
  have hk65 := P.hk65; have hm_k := P.hm_k
  obtain ⟨sf, rsf, hpcf, hmef, hcsf, hres⟩ :=
    fpLLLRange_spec_gen (maxSwaps := maxSwaps) hslice hL hmy mem P.hk1 P.hk65 P.hlo_hi (by omega) P.hsh2 P.htp hret
      (lllMathDetContract mem P (psi_init := psi_init) st0)
      (fun st hme => by
        have hB_st : stateToMat sb m B_init st = B_init := by
          rw [← hB0]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
          · have hmul : r.val * k + c.val < 65 * 65 := by
              have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
            exact getS_congr fun w hw => hme _ (by unfold bEntryAddr OFF_PB0; omega)
              (by unfold bEntryAddr OFF_PB0 OFF_S0_STK; omega)
          · rfl
        have hpsi_st : ∀ r < m, getU st (psiEntryAddr sb r) 4 = getU s0 (psiEntryAddr sb r) 4 := fun r hr =>
          getU_congr fun w hw => hme _ (by unfold psiEntryAddr OFF_PSI_ARR; omega)
            (by unfold psiEntryAddr OFF_PSI_ARR OFF_S0_STK; omega)
        have hInv_st : LLLMathInv sb m 0 m sh2 1 p B_init psi_init M_sq S1 G 0 st := by
          dsimp only [LLLMathInv]; rw [hB_st]
          refine ⟨sameRowLat_refl B_init, rfl, fun _ _ _ => rfl, hgs0, hrow0, hB190_0, ?_, ?_⟩
          · exact ⟨hchol0.hi, hchol0.hdet, hchol0.halpha_ge, hchol0.halpha_le, hchol0.hG_ge1, hchol0.hG_mono,
              hchol0.hG_big, hchol0.hlow0, hchol0.hmu, hchol0.hlov, fun _ h => by omega, fun _ _ h _ => by omega⟩
          · intro htp
            obtain ⟨hp1, hp2, hp3, hp4⟩ := hpsi0 htp
            have hp_eq : getU st (sb + OFF_P_LIMBS) 4 = getU s0 (sb + OFF_P_LIMBS) 4 :=
              getU_congr fun w hw => hme _ (by unfold OFF_P_LIMBS; omega)
                (by unfold OFF_P_LIMBS OFF_S0_STK; omega)
            obtain ⟨hp_a, hm_a, U, hUB, hUp⟩ := hp4
            exact ⟨hp1, hp2, hp_eq.trans hp3, hp_a, hm_a, U, hUB, fun r hr => by dsimp only; rw [hpsi_st r hr]; exact hUp r hr⟩
        refine ⟨⟨hInv_st, 0, st0, rfl, hB_st, fun _ r hr => (hpsi_st r hr).trans (hpsi0_eq r hr),
          fun _ h => by omega, fun _ h => by omega⟩, ?_⟩
        dsimp only [lllMathDetContract, lllMathContract]
        rw [hB_st]; exact hpot0)
      (fun st1 st2 hm hE0 => by
        dsimp only [lllMathDetContract, lllMathContract] at hE0 ⊢
        rcases hE0 with ⟨hE, n, st_f, hr, hmp⟩
        have hrd : ∀ a, rdW st2 a = rdW st1 a := fun a => by unfold rdW MachineState.getMem; rw [hm]
        have hB : stateToMat sb m B_init st2 = stateToMat sb m B_init st1 := by
          funext r c; dsimp only [stateToMat]; split_ifs
          · exact getS_congr fun _ _ => hrd _
          · rfl
        have hpsi : (fun r => getU st2 (psiEntryAddr sb r) 4) = fun r => getU st1 (psiEntryAddr sb r) 4 :=
          funext fun _ => getU_congr fun _ _ => hrd _
        exact ⟨by dsimp only [LLLEarlyInv] at hE ⊢; rw [hB, hpsi]; exact hE,
          n, st_f, hr, lllMatchesPure_of_mem_eq hm hmp⟩)
      (fun st1 st2 hm hI0 => by
        dsimp only [lllMathDetContract, lllMathContract] at hI0 ⊢
        rcases hI0 with ⟨hI, n, st_f, hr, hmp⟩
        have hrd : ∀ a, rdW st2 a = rdW st1 a := fun a => by unfold rdW MachineState.getMem; rw [hm]
        have hB : stateToMat sb m B_init st2 = stateToMat sb m B_init st1 := by
          funext r c; dsimp only [stateToMat]; split_ifs
          · exact getS_congr fun _ _ => hrd _
          · rfl
        have hmu : (fun a b => getS st2 (muTriAddr sb a b) 7) = fun a b => getS st1 (muTriAddr sb a b) 7 :=
          funext fun _ => funext fun _ => getS_congr fun _ _ => hrd _
        have hd : (fun a => getS st2 (dEntryAddr sb a) 14) = fun a => getS st1 (dEntryAddr sb a) 14 :=
          funext fun _ => getS_congr fun _ _ => hrd _
        have hp_eq : getU st2 (sb + OFF_P_LIMBS) 4 = getU st1 (sb + OFF_P_LIMBS) 4 :=
          getU_congr fun _ _ => hrd _
        have hpsi : (fun r => getU st2 (psiEntryAddr sb r) 4) = fun r => getU st1 (psiEntryAddr sb r) 4 :=
          funext fun _ => getU_congr fun _ _ => hrd _
        exact ⟨by dsimp only [LLLMathInv] at hI ⊢; rw [hB, hmu, hd, hp_eq, hpsi]; exact hI,
          n, st_f, hr, lllMatchesPure_of_mem_eq hm hmp⟩)
      hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  dsimp only [lllMathDetContract, lllMathContract] at hres
  refine ⟨sf, by simpa only [Nat.sub_zero] using rsf, hpcf, hmef, hcsf, ?_⟩
  rcases hres with ⟨hx10, ⟨hInv, n, st_f, hrun, hmp⟩⟩ | ⟨hx10, htp, ⟨hE, n, st_f, hrun, hmp⟩⟩
  · left
    refine ⟨hx10, hInv, n + 1, st_f, ?_, hmp⟩
    rw [lllPureRun_add, hrun]; simp only [lllPureRun, lt_irrefl, ↓reduceIte]
  · right
    exact ⟨hx10, htp, hE, n, st_f, hrun, hmp⟩

end Submission.Step0
