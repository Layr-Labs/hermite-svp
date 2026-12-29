import Submission.Step0.Step1TrialTail
import Submission.Step0.GenFPLLLDet

/-!
# Deterministic Step 1 Trial Specification (`Step1TrialDet`)
Proves `step1Trial_det_spec` for `step1TrialCode` exposing the unique pure `lllPureRun`
output state `st_f` and `LLLMatchesPure` across all 3 outcomes (`x10 ∈ {0#64, 1#64, 2#64}`),
without modifying `Step1TrialTail.lean` or `Step1Trial.lean`. Zero `sorry`, `native_decide`, bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Klein

/-- From `FPCholeskyInvGen` at `i = m` with `G = const` and `hgs_le`, extract `hMU_fit`, `hD_pos`, `hD_lt`. -/
private theorem chol_to_export_bounds {k m sh2 : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {M_sq : ℚ} {G : Nat → ℚ}
    (hm_k : m ≤ k) (hM_le : M_sq ≤ (2 : ℚ) ^ 500)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ M_sq)
    (hchol : FPCholeskyInvGen B MU D m 384 sh2 (136 / 100) G) :
    (∀ i j, j < i → i < m →
      -(2 ^ 384 : Int) + (2 ^ 258 : Int) ≤ MU i j ∧ MU i j ≤ (2 ^ 384 : Int) - (2 ^ 321 : Int)) ∧
    (∀ j < m, 0 < D j ∧ D j < (2 : Int) ^ 895) := by
  set P : ℚ := (2 : ℚ) ^ 384
  have hP_pos : (0 : ℚ) < P := by positivity
  constructor
  · intro i j hji him
    have hmu := hchol.hmu i j him hji
    have herr := hchol.hMU_err i j him hji
    have hGbig : G k * (8 : ℚ) ^ k * 10000 ≤ P := hchol.hG_big
    have habs : |(MU i j : ℚ) / P| ≤ 6 / 10 := by
      have htri := abs_sub_abs_le_abs_sub ((MU i j : ℚ) / P) (gsMuQ B i j (by omega) (by omega))
      have h1 : G j * (8 : ℚ) ^ j / P ≤ 1 / 1000 := by
        rw [div_le_iff₀ hP_pos]
        have hmul' : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
            (by positivity) (by linarith only [hchol.hG_ge1 k])
        have h1000' : G k * (8 : ℚ) ^ k * 1000 ≤ G k * (8 : ℚ) ^ k * 10000 :=
          mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity))
        have h1000 : G j * (8 : ℚ) ^ j * 1000 ≤ P :=
          (mul_le_mul_of_nonneg_right hmul' (by norm_num)).trans (h1000'.trans hGbig)
        have hdiv : (1 / 1000 : ℚ) * P = P / 1000 := by ring
        rw [hdiv, le_div_iff₀ (by norm_num : (0 : ℚ) < 1000)]; exact h1000
      have herr' : |(MU i j : ℚ) / P - gsMuQ B i j (by omega) (by omega)| ≤ 4 * (G j * (8 : ℚ) ^ j / P) := herr
      linarith only [htri, hmu, herr', h1]
    have hq_lo : -(6 / 10 : ℚ) * P ≤ (MU i j : ℚ) := by
      have := (abs_le.mp habs).1; rw [le_div_iff₀ hP_pos] at this; linarith only [this]
    have hq_hi : (MU i j : ℚ) ≤ (6 / 10 : ℚ) * P := by
      have := (abs_le.mp habs).2; rw [div_le_iff₀ hP_pos] at this; linarith only [this]
    have hbound1 : (-(2 ^ 384 : Int) + (2 ^ 258 : Int) : ℚ) ≤ -(6 / 10 : ℚ) * P := by
      push_cast; change -P + (2 : ℚ) ^ 258 ≤ -(6 / 10 : ℚ) * P
      have h1 : (2 : ℚ) ^ 258 ≤ (4 / 10 : ℚ) * P := by
        have hmul' : (2 : ℚ) ^ 258 * (2 : ℚ) ^ 126 = P :=
          (pow_add (2 : ℚ) 258 126).symm.trans (congrArg ((2 : ℚ) ^ ·) (by decide))
        have h2 : (1 : ℚ) ≤ (4 / 10 : ℚ) * (2 : ℚ) ^ 126 := by
          have : (10 : ℚ) ≤ (2 : ℚ) ^ 126 := le_trans (by norm_num : (10 : ℚ) ≤ (2 : ℚ) ^ 4) (pow_le_pow_right₀ (by norm_num) (by decide))
          linarith only [this]
        calc (2 : ℚ) ^ 258 = (2 : ℚ) ^ 258 * 1 := (mul_one _).symm
          _ ≤ (2 : ℚ) ^ 258 * ((4 / 10 : ℚ) * (2 : ℚ) ^ 126) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (4 / 10 : ℚ) * ((2 : ℚ) ^ 258 * (2 : ℚ) ^ 126) := by ring
          _ = (4 / 10 : ℚ) * P := by rw [hmul']
      calc -P + (2 : ℚ) ^ 258 ≤ -P + (4 / 10 : ℚ) * P := add_le_add (le_refl (-P)) h1
        _ = -(6 / 10 : ℚ) * P := by ring
    have hbound2 : (6 / 10 : ℚ) * P ≤ ((2 ^ 384 : Int) - (2 ^ 321 : Int) : ℚ) := by
      push_cast; change (6 / 10 : ℚ) * P ≤ P - (2 : ℚ) ^ 321
      have h1 : (2 : ℚ) ^ 321 ≤ (4 / 10 : ℚ) * P := by
        have hmul' : (2 : ℚ) ^ 321 * (2 : ℚ) ^ 63 = P :=
          (pow_add (2 : ℚ) 321 63).symm.trans (congrArg ((2 : ℚ) ^ ·) (by decide))
        have h2 : (1 : ℚ) ≤ (4 / 10 : ℚ) * (2 : ℚ) ^ 63 := by
          have : (10 : ℚ) ≤ (2 : ℚ) ^ 63 := le_trans (by norm_num : (10 : ℚ) ≤ (2 : ℚ) ^ 4) (pow_le_pow_right₀ (by norm_num) (by decide))
          linarith only [this]
        calc (2 : ℚ) ^ 321 = (2 : ℚ) ^ 321 * 1 := (mul_one _).symm
          _ ≤ (2 : ℚ) ^ 321 * ((4 / 10 : ℚ) * (2 : ℚ) ^ 63) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (4 / 10 : ℚ) * ((2 : ℚ) ^ 321 * (2 : ℚ) ^ 63) := by ring
          _ = (4 / 10 : ℚ) * P := by rw [hmul']
      calc (6 / 10 : ℚ) * P = P - (4 / 10 : ℚ) * P := by ring
        _ ≤ P - (2 : ℚ) ^ 321 := sub_le_sub (le_refl P) h1
    exact ⟨by exact_mod_cast le_trans hbound1 hq_lo, by exact_mod_cast le_trans hq_hi hbound2⟩
  · intro j hj
    have hpos := (fp_gen_D_pos hchol hj).2
    have herr := hchol.hD_err j hj
    have hgs := hgs_le j (by omega)
    have hgsS_le : gsSqS B j (by omega) sh2 ≤ M_sq := by
      unfold gsSqS
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ sh2 := one_le_pow₀ (by norm_num)
      exact le_trans (div_le_self (le_of_lt (bStar_props B hchol.hdet j (by omega)).2.1) h1) hgs
    have hDq_lt : (D j : ℚ) < (2 : ℚ) ^ 895 := by
      have hrel : (D j : ℚ) / (2 : ℚ) ^ 384 ≤ 2 * gsSqS B j (by omega) sh2 := by
        have h1 : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 := by
          rw [div_le_one hP_pos]
          have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
            mul_le_mul (hchol.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
              (by positivity) (by linarith only [hchol.hG_ge1 k])
          have h10000 : G k * (8 : ℚ) ^ k ≤ G k * (8 : ℚ) ^ k * 10000 :=
            le_mul_of_one_le_right (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) (by norm_num)
          exact (hmul.trans h10000).trans hchol.hG_big
        have habs := (abs_le.mp herr).2
        have hgs_pos := gsSqS_pos B hchol.hdet (by omega : j < k) sh2
        have hmul2 : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 * gsSqS B j (by omega) sh2 ≤ gsSqS B j (by omega) sh2 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hgs_pos.le
        linarith only [habs, hmul2]
      have hD_le : (D j : ℚ) ≤ 2 * M_sq * (2 : ℚ) ^ 384 := by
        rw [div_le_iff₀ hP_pos] at hrel
        exact hrel.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgsS_le (by norm_num)) hP_pos.le)
      have hD_le2 : (D j : ℚ) ≤ 2 * (2 : ℚ) ^ 500 * (2 : ℚ) ^ 384 :=
        hD_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hP_pos.le)
      have hpow : 2 * (2 : ℚ) ^ 500 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895 := by
        have h1 : 2 * (2 : ℚ) ^ 500 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 885 := by
          have ha : (2 : ℚ) * (2 : ℚ) ^ 500 = (2 : ℚ) ^ 501 := by rw [← pow_succ']
          rw [ha]; exact (pow_add (2 : ℚ) 501 384).symm.trans (congrArg ((2 : ℚ) ^ ·) (by decide))
        rw [h1]; exact pow_lt_pow_right₀ (by norm_num) (by decide)
      exact lt_of_le_of_lt hD_le2 hpow
    exact ⟨hpos, by exact_mod_cast hDq_lt⟩


private theorem nat_lt_two_pow_of_int {a n : Nat} (h : (a : Int) < (2 : Int) ^ n) : a < 2 ^ n := by
  have : ((a : Nat) : Int) < ((2 ^ n : Nat) : Int) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  exact Int.ofNat_lt.mp this


private theorem getU_eq_getS_of_pos {s : State} {ptr L : Nat} (h : 0 < getS s ptr L) :
    (getU s ptr L : Int) = getS s ptr L := by
  unfold getS at h ⊢; dsimp only at h ⊢
  split_ifs at h ⊢ with hlt
  · rfl
  · exfalso
    have hlt2 : (getU s ptr L : Int) < (2 : Int) ^ (64 * L) := by exact_mod_cast getU_lt s ptr L
    have hneg : (getU s ptr L : Int) - (2 : Int) ^ (64 * L) < 0 := sub_neg.mpr hlt2
    exact not_lt.mpr (le_of_lt h) hneg

private theorem dBabaiMaxBit_congr (sTop : Nat) {D1 D2 : Nat → Nat} :
    ∀ m, (∀ j < m, D1 j = D2 j) → dBabaiMaxBit sTop D1 m = dBabaiMaxBit sTop D2 m
  | 0, _ => rfl
  | m + 1, h => by
      unfold dBabaiMaxBit
      rw [dBabaiMaxBit_congr sTop m (fun j hj => h j (by omega)), h m (by omega)]

private theorem dBabaiShift_congr (sTop : Nat) {D1 D2 : Nat → Nat} {m : Nat}
    (h : ∀ j < m, D1 j = D2 j) : dBabaiShift sTop D1 m = dBabaiShift sTop D2 m :=
  congrArg (· - 40) (dBabaiMaxBit_congr sTop m h)


private theorem kleinTri_le_2080 {m : Nat} (hm : m ≤ 65) : kleinTriWords m ≤ 2080 := by
  unfold kleinTriWords; have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul hm (by omega); omega

private theorem s1t_not_export_stk {sb m i : Nat} (hm : m ≤ 65) (hi : i < 7) :
    ¬ Step1ExportMod sb m (sb + OFF_S0_STK + 8 * (16 + i)) := by
  have htri := kleinTri_le_2080 hm
  have hm2 : m * m ≤ 65 * 65 := Nat.mul_le_mul hm hm
  unfold Step1ExportMod InRange OFF_S0_STK OFF_DIVTMP OFF_M_KLEIN OFF_MU_BABAI OFF_D_BABAI OFF_D_BABAI_SHIFT OFF_KLEIN_PARAMS
  omega

private theorem not_step1ExportMod_of_lt {sb m a : Nat} (ha : a < sb + OFF_DIVTMP) :
    ¬ Step1ExportMod sb m a := by
  unfold Step1ExportMod InRange OFF_S0_STK OFF_DIVTMP OFF_M_KLEIN OFF_MU_BABAI OFF_D_BABAI OFF_D_BABAI_SHIFT OFF_KLEIN_PARAMS at *
  omega

private theorem not_step1ExportMod_of_psi_p {sb m a : Nat} (hm : m ≤ 65)
    (hlo : sb + OFF_P_LIMBS ≤ a) (hhi : a < sb + OFF_T_SQ) :
    ¬ Step1ExportMod sb m a := by
  have htri : kleinTriWords m ≤ 2080 := by
    unfold kleinTriWords; have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul hm (by omega); omega
  have hm2 : m * m ≤ 65 * 65 := Nat.mul_le_mul hm hm
  unfold Step1ExportMod InRange OFF_P_LIMBS OFF_T_SQ OFF_S0_STK OFF_DIVTMP OFF_M_KLEIN OFF_MU_BABAI OFF_D_BABAI OFF_D_BABAI_SHIFT OFF_KLEIN_PARAMS at *
  omega


/-- Tail of `step1TrialCode` (`[43..58]`): runs `step1RminGate`, aborts with `x10 = 1#64` if `D[0] ≤ thresh`,
else calls `fpCholExport` and returns `x10 = 0#64` with full `KleinNDMemValid` + `Babai.Init` tables. -/
theorem step1Trial_tail_det {regions : MemoryRegions} {image : Image}
    {myBase sb k m outPtr sp p maxSwaps ret cyc0 : Nat} {T : Step1TrialBases} {s0 sL sR : State}
    {B_init : Fin k → Fin k → Int} {psi_init : Nat → Nat} {M_sq S1 : ℚ}
    (hslice : SliceAt image myBase (step1TrialCode myBase T))
    (hT : T.SlicesOk image) (hmy : myBase + 59 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hm1 : 1 ≤ m) (hm_k : m ≤ k) (hk65 : k ≤ 65) (hm65 : m ≤ 65)
    (hsp_le : sp ≤ 139) (hM_le : M_sq ≤ (2 : ℚ) ^ 500)
    (hp_lt : p < 2 ^ 144) (hp_mem : getU s0 (sb + OFF_P_LIMBS) 4 = p)
    (hdet_lt : getU s0 sb 2 < 2 ^ 105)
    (hsTop_pos : 0 < getU s0 (sb + OFF_S_TOP_SQ) 2)
    (hsTop_lt : getU s0 (sb + OFF_S_TOP_SQ) 2 < 2 ^ 124)
    (hN_post : ∀ s_post : State,
      LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m s_post →
      ((p * p * (getU s0 sb 2 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38) < getU s_post (dEntryAddr sb 0) 14 →
      ∀ j < m,
        let N := ((getU s_post (dEntryAddr sb j) 14 * PI_136) / 2 ^ 384) / getU s0 (sb + OFF_S_TOP_SQ) 2
        2 ^ 76 ≤ N ∧ N < 2 ^ 104)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hra : s0.getReg .x1 = pcAt ret)
    (hInvL : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sL)
    (hmem_sL_s0 : MemExcept s0 sL (fun a => InRange a (sb + OFF_S0_STK + 128) (sb + OFF_S0_STK + 184) ∨ LLLRangeMod sb k 0 m 1 a))
    (h18_sL : sL.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (h19_sL : sL.getReg .x19 = BitVec.ofNat 64 sb)
    (h21_sL : sL.getReg .x21 = BitVec.ofNat 64 m)
    (h23_sL : sL.getReg .x23 = BitVec.ofNat 64 (2 * sp))
    (hsave_sL : ∀ i < 7, rdW sL (sb + OFF_S0_STK + 8 * (16 + i)) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | _ => s0.getReg .x23)
    (hcs_oth_sL : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      sL.getReg r = s0.getReg r)
    (hrunR : GuardedRunsLe regions image s0 sR cyc0 cyc0)
    (hcycR : cyc0 ≤ ((2 * maxSwaps + m) * LLL_ITER_CYC + 100) + (50000 * k + 1500) + 45)
    (hpR : sR.pc = pcAt (myBase + 43))
    (hcsR : ∀ r, IsCalleeSaved r → r ≠ .x1 → sR.getReg r = sL.getReg r)
    (hmemR_sL : MemExcept sL sR (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920))) :
    let detSq := getU s0 sb 2
    let thresh := ((p * p * (detSq + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)
    let sTop := getU s0 (sb + OFF_S_TOP_SQ) 2
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (cyStep1Trial k m maxSwaps) (cyStep1Trial k m maxSwaps) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (Step1TrialMod sb k m outPtr) ∧
      MemExcept sL sf (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨ Step1ExportMod sb m a) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      ( (sf.getReg .x10 = 1#64 ∧
          LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
          getU sf (dEntryAddr sb 0) 14 ≤ thresh) ∨
        (sf.getReg .x10 = 0#64 ∧
          LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
          thresh < getU sf (dEntryAddr sb 0) 14 ∧
          let Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
          let dsh := dBabaiShift sTop Dfn m
          let M_Klein : Nat → Nat → Int := fun i j => (-(getS sf (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258
          let params : Nat → KleinCoordParam := fun j => step1KleinParam (Dfn j) sTop
          (∀ outZPtr, BufOk regions image outZPtr m true →
            (outZPtr + 8 * m ≤ sb + KLEIN_OFF_M ∨ sb + KLEIN_OFF_QCNT + 32 ≤ outZPtr) →
            KleinNDMemValid regions image sf sb outZPtr m M_Klein params) ∧
          (∀ j r, j < m → r < m →
            if r < j then
              (rdW sf (muBabaiAddr sb m j r)).toInt = (getS sf (muTriAddr sb j r) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
            else rdW sf (muBabaiAddr sb m j r) = 0#64) ∧
          rdW sf (sb + OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dsh ∧
          (∀ j < m, rdW sf (dBabaiAddr sb j) = BitVec.ofNat 64 (Dfn j / 2 ^ dsh) ∧ Dfn j / 2 ^ dsh < 2 ^ 41) ∧
          (2 * sTop * 2 ^ 352) / 2 ^ dsh < 2 ^ 41) ) := by
  intro detSq thresh sTop
  have hsb_lt := mem.hsb_lt
  have hfl : ∀ t < 59, t < (step1TrialCode myBase T).length := fun t ht => by rw [step1TrialCode_length]; exact ht
  have hstk : BufOk regions image (sb + OFF_S0_STK) 23 true :=
    mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
  let savedW : Nat → BitVec 64 := fun i =>
    match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                 | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                 | _ => s0.getReg .x23
  -- Call 3: step1RminGate(sb, sh2) [43..45]
  obtain ⟨g1, rg1, hpg1, hmg1, hx10_g1, hrg1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpR) hpR (by decide)
  obtain ⟨g2, rg2, hpg2, hmg2, hx11_g2, hrg2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpg1) hpg1 (by decide)
  obtain ⟨g3, rg3, hpg3, hmg3, hx1_g3, hrg3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpg2) hpg2
    (pcAt_jl_small (by omega) (by have := hT.hbRminGate; omega)) (by decide)
  have hmg3_R : g3.mem = sR.mem := hmg3.trans (hmg2.trans hmg1)
  have hmem_g3_s0 : MemExcept s0 g3 (fun a => InRange a (sb + OFF_S0_STK + 128) (sb + OFF_S0_STK + 184) ∨
      LLLRangeMod sb k 0 m 1 a ∨ InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920)) := fun a ha hn => by
    have h1 : rdW g3 a = rdW sR a := by unfold rdW MachineState.getMem; rw [hmg3_R]
    rw [h1, hmemR_sL.rdW_eq ha (fun h => hn (Or.inr (Or.inr h))),
        hmem_sL_s0.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inl h1)) (fun h2 => hn (Or.inr (Or.inl h2))))]
  have hp_g3 : getU g3 (sb + OFF_P_LIMBS) 4 = p :=
    (getU_congr fun w hw => hmem_g3_s0.rdW_eq (by have := (mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4)
      (by unfold OFF_P_LIMBS; omega) (by unfold OFF_P_LIMBS REGION_AB_BYTES; omega)).lt_pow64; clear * - this hw; omega)
      (by rintro (h | h | h)
          · unfold InRange OFF_P_LIMBS OFF_S0_STK at h; clear * - h hw; omega
          · have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_P_LIMBS OFF_PSI_ARR OFF_T_SQ at this; clear * - this hw; omega
          · unfold InRange OFF_P_LIMBS OFF_DIVTMP at h; clear * - h hw; omega)).trans hp_mem
  have hdet_g3 : getU g3 sb 2 = detSq :=
    getU_congr fun w hw => hmem_g3_s0.rdW_eq (by clear * - hsb_lt hw; unfold REGION_AB_BYTES at hsb_lt; omega)
      (by rintro (h | h | h)
          · unfold InRange OFF_S0_STK at h; clear * - h hw; omega
          · have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_PSI_ARR OFF_T_SQ at this; clear * - this hw; omega
          · unfold InRange OFF_DIVTMP at h; clear * - h hw; omega)
  obtain ⟨sG, rG, hpG, hmemG, hcsG, hx10_G⟩ := step1RminGate_spec (sh2 := 2 * sp) (ret := myBase + 46) hT.hRminGate hT.hL.hB hT.hbRminGate mem
    (by clear * - hsp_le; omega) (by rw [hp_g3]; exact hp_lt) (by rw [hdet_g3]; exact hdet_lt) (ret_lt_pow64_of_small (by omega)) hpg3
    hx1_g3
    (by rw [hrg3 .x10 (by decide), hrg2 .x10 (by decide), hx10_g1, hcsR .x19 (by decide) (by decide), h19_sL])
    (by rw [hrg3 .x11 (by decide), hx11_g2, hrg1 .x23 (by decide), hcsR .x23 (by decide) (by decide), h23_sL])
  have hcs_sG : ∀ r, IsCalleeSaved r → r ≠ .x1 → sG.getReg r = sL.getReg r := fun r hr h1 =>
    (hcsG r hr).trans ((hrg3 r h1).trans ((hrg2 r (s1t_cs_ne hr).2.2.2.2.1).trans ((hrg1 r (s1t_cs_ne hr).2.2.2.1).trans (hcsR r hr h1))))
  have hmem_sG_sL : MemExcept sL sG (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920)) := fun a ha hn => by
    rw [hmemG a ha (by unfold InRange at hn; clear * - hn; omega)]
    have : rdW g3 a = rdW sR a := by unfold rdW MachineState.getMem; rw [hmg3_R]
    rw [this, hmemR_sL.rdW_eq ha hn]
  have hInv_sG : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sG :=
    s1t_lllMathInv_congr
      (fun r hr c hc => getS_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.bEntry_ok (j := r) (i := c) hk65 (by omega) hc).lt_pow64; clear * - this hw; omega)
        (by have hmul : r * k + c < 65 * 65 := by have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
            unfold InRange bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hmul hw; omega))
      (fun a ha b hba => getS_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.muTri_ok (i := a) (j := b) (by omega) hba).lt_pow64; clear * - this hw; omega)
        (by have htri : a * (a - 1) / 2 + b < 2080 := by have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
            unfold InRange muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega))
      (fun a ha => getS_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.dEntry_ok (j := a) (by omega)).lt_pow64; clear * - this hw; omega)
        (by unfold InRange dEntryAddr OFF_D OFF_DIVTMP; clear * - ha hm65 hw; omega))
      (getU_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4) (by unfold OFF_P_LIMBS; omega) (by unfold OFF_P_LIMBS REGION_AB_BYTES; omega)).lt_pow64; clear * - this hw; omega)
        (by unfold InRange OFF_P_LIMBS OFF_DIVTMP; clear * - hw; omega))
      (fun r hr => getU_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.psiEntry_ok (j := r) (by omega)).lt_pow64; clear * - this hw; omega)
        (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; clear * - hr hm65 hw; omega))
      hInvL
  have hD0_g3 : getU g3 (dEntryAddr sb 0) 14 = getU sG (dEntryAddr sb 0) 14 :=
    (getU_congr fun w hw => hmemG _ (by have := (mem.dEntry_ok (j := 0) (by decide)).lt_pow64; clear * - this hw; omega)
      (by unfold dEntryAddr OFF_D OFF_DIVTMP; clear * - hw; omega)).symm
  have hsave_sG : ∀ i < 7, rdW sG (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
    rw [hmem_sG_sL.rdW_eq (by have := hstk.lt_pow64; clear * - this hi; omega) (by unfold InRange OFF_S0_STK OFF_DIVTMP; clear * - hi; omega)]
    exact hsave_sL i hi
  have hrun_sG := (hrunR.thenDo (GuardedRunsLe.of_exact ((rg1.thenDo rg2).thenDo rg3))).thenDo rG
  rw [hp_g3, hdet_g3, hD0_g3] at hx10_G
  by_cases hle : getU sG (dEntryAddr sb 0) 14 ≤ thresh
  · -- Abort: x10 = 1#64 -> branch 46 taken to epilogue (51)!
    rw [if_pos hle] at hx10_G
    obtain ⟨j1, rj1, hpj1, hmj1, hrj1⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpG) hpG
      (by rw [hx10_G, getReg_x0]; decide)
      (by rw [show (BitVec.ofNat 13 20) = BitVec.ofNat 13 (4 * 5) by decide]; exact s1t_pcAt_br myBase hmy (by decide) (by decide))
    obtain ⟨sf, repi, hpcf, hmf, hx10_f, hcsf⟩ := step1Trial_epilogue hslice hmy mem hret hpj1
      ((hrj1 .x18).trans ((hcs_sG .x18 (by decide) (by decide)).trans h18_sL))
      (fun i hi => by unfold rdW MachineState.getMem; rw [hmj1]; exact hsave_sG i hi)
      (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrj1 r).trans ((hcs_sG r hr h1).trans (hcs_oth_sL r hr h1 h18 h19 h20 h21 h22 h23))) hra
    have hmf_sG : sf.mem = sG.mem := hmf.trans hmj1
    have hInv_sf : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf :=
      s1t_lllMathInv_congr
        (fun _ _ _ _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG])
        (fun _ _ _ _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG])
        (fun _ _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG])
        (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG])
        (fun _ _ => getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG]) hInv_sG
    have hD0_sf : getU sf (dEntryAddr sb 0) 14 = getU sG (dEntryAddr sb 0) 14 :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG]
    refine ⟨sf, ((hrun_sG.thenDo (GuardedRunsLe.of_exact rj1)).thenDo (GuardedRunsLe.of_exact repi)).mono
      (by clear * - hcycR; unfold cyStep1Trial; omega) (by clear * - hcycR; unfold cyStep1Trial; omega),
      hpcf,
      fun a ha hn => by
        have : rdW sf a = rdW sG a := by unfold rdW MachineState.getMem; rw [hmf_sG]
        rw [this,
            hmem_sG_sL.rdW_eq ha (fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; clear * - h; omega)))))),
            hmem_sL_s0.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inl (by unfold InRange at h1 ⊢; clear * - h1; omega))) (fun h2 => hn (Or.inr (Or.inl h2))))],
      fun a ha hn => by
        have h1 : rdW sf a = rdW sG a := by unfold rdW MachineState.getMem; rw [hmf_sG]
        rw [h1, hmem_sG_sL.rdW_eq ha (fun h => hn (Or.inl h))],
      hcsf, Or.inl ⟨hx10_f.trans ((hrj1 .x10).trans hx10_G), hInv_sf, hD0_sf.symm ▸ hle⟩⟩
  · -- Pass r_min gate (`thresh < D[0]`): branch 46 not taken -> call fpCholExport(sb, m) [47..50]
    rw [if_neg hle] at hx10_G
    have hgt : thresh < getU sG (dEntryAddr sb 0) 14 := Nat.lt_of_not_ge hle
    obtain ⟨j0, rj0, hpj0, hmj0, hrj0⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpG) hpG
      (by rw [hx10_G, getReg_x0])
    obtain ⟨x1', rx1', hpx1', hmx1', hx10_x1, hrx1'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpj0) hpj0 (by decide)
    obtain ⟨x2', rx2', hpx2', hmx2', hx11_x2, hrx2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpx1') hpx1' (by decide)
    obtain ⟨x3', rx3', hpx3', hmx3', hx1_x3, hrx3'⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpx2') hpx2'
      (pcAt_jl_small (by clear * - hmy; omega) (by have := hT.hbCholExport; clear * - this; omega)) (by decide)
    have hmx3_G : x3'.mem = sG.mem := hmx3'.trans (hmx2'.trans (hmx1'.trans hmj0))
    have hchol_bounds := chol_to_export_bounds hm_k hM_le hInv_sG.2.2.2.1 hInv_sG.2.2.2.2.2.2.1
    have hD_x3_eq : ∀ j, getU x3' (dEntryAddr sb j) 14 = getU sG (dEntryAddr sb j) 14 := fun j =>
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmx3_G]
    have hD_sG_eq_getS : ∀ j < m, (getU sG (dEntryAddr sb j) 14 : Int) = getS sG (dEntryAddr sb j) 14 := fun j hj =>
      getU_eq_getS_of_pos (hchol_bounds.2 j hj).1
    have hsTop_x3 : getU x3' (sb + OFF_S_TOP_SQ) 2 = sTop :=
      getU_congr fun w hw => by
        have h1 : rdW x3' (sb + OFF_S_TOP_SQ + 8 * w) = rdW sG (sb + OFF_S_TOP_SQ + 8 * w) := by unfold rdW MachineState.getMem; rw [hmx3_G]
        have hlt64 : sb + OFF_S_TOP_SQ + 8 * w < 2 ^ 64 := by
          have := (mem.sub_bufOk (byteOff := OFF_S_TOP_SQ) (words := 2) (by clear * -; unfold OFF_S_TOP_SQ; omega) (by clear * -; unfold OFF_S_TOP_SQ REGION_AB_BYTES; omega)).lt_pow64
          clear * - this hw; omega
        rw [h1, hmem_sG_sL.rdW_eq hlt64 (by unfold InRange OFF_S_TOP_SQ OFF_DIVTMP; clear * - hw; omega),
            hmem_sL_s0.rdW_eq hlt64 (by rintro (h | h)
                                        · unfold InRange OFF_S_TOP_SQ OFF_S0_STK at h; clear * - h hw; omega
                                        · have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_S_TOP_SQ OFF_PSI_ARR OFF_T_SQ at this; clear * - this hw; omega)]
    obtain ⟨sX, rX, hpX, hmemX, hcsX, hKleinX, hMuBX, hShX, hDBX, hCsX⟩ := fpCholExport_spec (ret := myBase + 50)
      hT.hCholExport hT.hE hT.hbCholExport mem hm1 hm65 (ret_lt_pow64_of_small (by clear * - hmy; omega))
      (fun i j hji him => by
        have : getS x3' (muTriAddr sb i j) 7 = getS sG (muTriAddr sb i j) 7 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmx3_G]
        rw [this]; exact hchol_bounds.1 i j hji him)
      (by rw [hsTop_x3]; exact hsTop_pos) (by rw [hsTop_x3]; exact hsTop_lt)
      (fun j hj => by rw [hD_x3_eq j]; exact Int.ofNat_lt.mp ((hD_sG_eq_getS j hj).symm ▸ (hchol_bounds.2 j hj).1))
      (fun j hj => by rw [hD_x3_eq j]; exact nat_lt_two_pow_of_int ((hD_sG_eq_getS j hj).symm ▸ (hchol_bounds.2 j hj).2))
      (fun j hj => by rw [hD_x3_eq j, hsTop_x3]; exact hN_post sG hInv_sG hgt j hj)
      hpx3' hx1_x3
      (by rw [hrx3' .x10 (by decide), hrx2' .x10 (by decide), hx10_x1, hrj0 .x19, hcs_sG .x19 (by decide) (by decide), h19_sL])
      (by rw [hrx3' .x11 (by decide), hx11_x2, hrx1' .x21 (by decide), hrj0 .x21, hcs_sG .x21 (by decide) (by decide), h21_sL])
    obtain ⟨z0, rz0, hpz0, hmz0, hx10_z0, hrz0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpX) hpX (by decide)
    have hcs_z0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z0.getReg r = sL.getReg r := fun r hr h1 =>
      (hrz0 r (s1t_cs_ne hr).2.2.2.1).trans ((hcsX r hr).trans ((hrx3' r h1).trans
        ((hrx2' r (s1t_cs_ne hr).2.2.2.2.1).trans ((hrx1' r (s1t_cs_ne hr).2.2.2.1).trans ((hrj0 r).trans (hcs_sG r hr h1))))))
    have hsave_z0 : ∀ i < 7, rdW z0 (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
      have h1 : rdW z0 (sb + OFF_S0_STK + 8 * (16 + i)) = rdW sX (sb + OFF_S0_STK + 8 * (16 + i)) := by unfold rdW MachineState.getMem; rw [hmz0]
      rw [h1, hmemX.rdW_eq (by have := hstk.lt_pow64; clear * - this hi; omega) (s1t_not_export_stk hm65 hi)]
      have h2 : rdW x3' (sb + OFF_S0_STK + 8 * (16 + i)) = rdW sG (sb + OFF_S0_STK + 8 * (16 + i)) := by unfold rdW MachineState.getMem; rw [hmx3_G]
      rw [h2]; exact hsave_sG i hi
    obtain ⟨sf, repi, hpcf, hmf, hx10_f, hcsf⟩ := step1Trial_epilogue hslice hmy mem hret hpz0
      ((hcs_z0 .x18 (by decide) (by decide)).trans h18_sL) hsave_z0
      (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs_z0 r hr h1).trans (hcs_oth_sL r hr h1 h18 h19 h20 h21 h22 h23)) hra
    have hmf_sX : sf.mem = sX.mem := hmf.trans hmz0
    have hmem_sf_sG : MemExcept sG sf (Step1ExportMod sb m) := fun a ha hn => by
      have h1 : rdW sf a = rdW sX a := by unfold rdW MachineState.getMem; rw [hmf_sX]
      have h2 : rdW x3' a = rdW sG a := by unfold rdW MachineState.getMem; rw [hmx3_G]
      rw [h1, hmemX.rdW_eq ha hn, h2]
    have hp_buf := mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4) (by clear * -; unfold OFF_P_LIMBS; omega) (by clear * -; unfold OFF_P_LIMBS REGION_AB_BYTES; omega)
    have hInv_sf : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf :=
      s1t_lllMathInv_congr
        (fun r hr c hc => getS_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := (mem.bEntry_ok (j := r) (i := c) hk65 (Nat.lt_of_lt_of_le hr hm_k) hc).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by have hmul := s1t_rk_lt_4225 hk65 (Nat.lt_of_lt_of_le hr hm65) hc
                                        unfold bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hmul hw; omega)))
        (fun a ha b hba => getS_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := (mem.muTri_ok (i := a) (j := b) (Nat.lt_of_lt_of_le ha hm65) hba).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le ha hm65) hba
                                        unfold muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega)))
        (fun a ha => getS_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := (mem.dEntry_ok (j := a) (Nat.lt_of_lt_of_le ha hm65)).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by unfold dEntryAddr OFF_D OFF_DIVTMP; clear * - ha hm65 hw; omega)))
        (getU_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := hp_buf.lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_psi_p hm65 (by clear * - hw; omega) (by unfold OFF_P_LIMBS OFF_T_SQ; clear * - hw; omega)))
        (fun r hr => getU_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := (mem.psiEntry_ok (j := r) (Nat.lt_of_lt_of_le hr hm65)).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_psi_p hm65 (by unfold psiEntryAddr OFF_PSI_ARR OFF_P_LIMBS; clear * - hw; omega)
            (by unfold psiEntryAddr OFF_PSI_ARR OFF_T_SQ; clear * - hr hm65 hw; omega)))
        hInv_sG
    have hD_sf_x3 : ∀ j < m, getU sf (dEntryAddr sb j) 14 = getU x3' (dEntryAddr sb j) 14 := fun j hj =>
      getU_congr fun w hw => by
        rw [hmem_sf_sG.rdW_eq (by have := (mem.dEntry_ok (j := j) (Nat.lt_of_lt_of_le hj hm65)).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by unfold dEntryAddr OFF_D OFF_DIVTMP; clear * - hj hm65 hw; omega))]
        unfold rdW MachineState.getMem; rw [hmx3_G]
    have hMU_sf_x3 : ∀ i < m, ∀ j < i, getS sf (muTriAddr sb i j) 7 = getS x3' (muTriAddr sb i j) 7 := fun i hi j hji =>
      getS_congr fun w hw => by
        rw [hmem_sf_sG.rdW_eq (by have := (mem.muTri_ok (i := i) (j := j) (Nat.lt_of_lt_of_le hi hm65) hji).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le hi hm65) hji
                                        unfold muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega))]
        unfold rdW MachineState.getMem; rw [hmx3_G]
    have hsh_eq : dBabaiShift sTop (fun j => getU sf (dEntryAddr sb j) 14) m =
        dBabaiShift sTop (fun j => getU x3' (dEntryAddr sb j) 14) m := dBabaiShift_congr sTop hD_sf_x3
    have hrun_tot := (((hrun_sG.thenDo (GuardedRunsLe.of_exact (((rj0.thenDo rx1').thenDo rx2').thenDo rx3'))).thenDo rX).thenDo
      (GuardedRunsLe.of_exact rz0)).thenDo (GuardedRunsLe.of_exact repi)
    refine ⟨sf, hrun_tot.mono (by clear * - hcycR; unfold cyStep1Trial; omega) (by clear * - hcycR; unfold cyStep1Trial; omega),
      hpcf,
      fun a ha hn => by
        rw [hmem_sf_sG.rdW_eq ha (fun h => hn (Or.inr (Or.inr (Or.inl h)))),
            hmem_sG_sL.rdW_eq ha (fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl (s1t_inRange_sub h le_rfl (by clear * -; omega))))))),
            hmem_sL_s0.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inl (s1t_inRange_sub h1 (by clear * -; omega) le_rfl))) (fun h2 => hn (Or.inr (Or.inl h2))))],
      fun a ha hn => by
        rw [hmem_sf_sG.rdW_eq ha (fun h => hn (Or.inr h)), hmem_sG_sL.rdW_eq ha (fun h => hn (Or.inl h))],
      hcsf, Or.inr ⟨hx10_f.trans (by rw [hx10_z0]; decide), hInv_sf, by rw [hD_sf_x3 0 hm1, hD_x3_eq 0]; exact hgt, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro outZPtr houtZ hdisjZ
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hKleinX outZPtr houtZ hdisjZ
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
      · intro j i hji him
        have hrw : ∀ a, rdW sf a = rdW sX a := fun a => by unfold rdW MachineState.getMem; rw [hmf_sX]
        have hkm := h9 j i hji him
        dsimp only at hkm ⊢
        rw [hrw, hrw, hMU_sf_x3 i him j hji]; exact hkm
      · intro j hjm
        have hrw : ∀ a, rdW sf a = rdW sX a := fun a => by unfold rdW MachineState.getMem; rw [hmf_sX]
        have hkp := h10 j hjm
        dsimp only at hkp ⊢
        rw [hrw, hrw, hrw, hrw, hD_sf_x3 j hjm, ← hsTop_x3]; exact hkp
    · intro j r hjm hrm
      have h1 : rdW sf (muBabaiAddr sb m j r) = rdW sX (muBabaiAddr sb m j r) := by unfold rdW MachineState.getMem; rw [hmf_sX]
      have h2 := hMuBX j r hjm hrm
      split_ifs at h2 ⊢ with hrj
      · rw [h1, hMU_sf_x3 j hjm r hrj]; exact h2
      · rw [h1]; exact h2
    · have h1 : rdW sf (sb + OFF_D_BABAI_SHIFT) = rdW sX (sb + OFF_D_BABAI_SHIFT) := by unfold rdW MachineState.getMem; rw [hmf_sX]
      rw [h1, hsh_eq, ← hsTop_x3]; exact hShX
    · intro j hjm
      have h1 : rdW sf (dBabaiAddr sb j) = rdW sX (dBabaiAddr sb j) := by unfold rdW MachineState.getMem; rw [hmf_sX]
      have hdb := hDBX j hjm
      dsimp only at hdb ⊢
      rw [h1, hsh_eq, hD_sf_x3 j hjm, ← hsTop_x3]; exact hdb
    · rw [hsh_eq, ← hsTop_x3]; exact hCsX



private theorem lllMatchesPure_of_memExcept_divExport {regions : MemoryRegions} {image : Image}
    {k sb m : Nat} {B_init : Fin k → Fin k → Int} {st : LLLPureState k} {sL sf : State}
    (mem : Step0Mem regions image sb) (hm_k : m ≤ k) (hk65 : k ≤ 65) (hm65 : m ≤ 65)
    (hmem : MemExcept sL sf (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨ Step1ExportMod sb m a))
    (hmatch : LLLMatchesPure sb m 1 B_init m st sL) :
    LLLMatchesPure sb m 1 B_init m st sf :=
  lllMatchesPure_congr
    (fun r hr c hc => getS_congr fun w hw => hmem.rdW_eq
      (by have := (mem.bEntry_ok (j := r) (i := c) hk65 (Nat.lt_of_lt_of_le hr hm_k) hc).lt_pow64; clear * - this hw; omega)
      (by have hmul := s1t_rk_lt_4225 hk65 (Nat.lt_of_lt_of_le hr hm65) hc
          rintro (h | h)
          · unfold InRange bEntryAddr OFF_PB0 OFF_DIVTMP at h; clear * - h hmul hw; omega
          · exact not_step1ExportMod_of_lt (by unfold bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hmul hw; omega) h))
    (fun _ r hr => getU_congr fun w hw => hmem.rdW_eq
      (by have := (mem.psiEntry_ok (j := r) (Nat.lt_of_lt_of_le hr hm65)).lt_pow64; clear * - this hw; omega)
      (by rintro (h | h)
          · unfold InRange psiEntryAddr OFF_PSI_ARR OFF_DIVTMP at h; clear * - h hr hm65 hw; omega
          · exact not_step1ExportMod_of_psi_p hm65
              (by unfold psiEntryAddr OFF_PSI_ARR OFF_P_LIMBS; clear * - hw; omega)
              (by unfold psiEntryAddr OFF_PSI_ARR OFF_T_SQ; clear * - hr hm65 hw; omega) h))
    (fun a ha b hba => getS_congr fun w hw => hmem.rdW_eq
      (by have := (mem.muTri_ok (i := a) (j := b) (Nat.lt_of_lt_of_le ha hm65) hba).lt_pow64; clear * - this hw; omega)
      (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le ha hm65) hba
          rintro (h | h)
          · unfold InRange muTriAddr OFF_MU OFF_DIVTMP at h; clear * - h htri hw; omega
          · exact not_step1ExportMod_of_lt (by unfold muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega) h))
    (fun a ha => getS_congr fun w hw => hmem.rdW_eq
      (by have := (mem.dEntry_ok (j := a) (Nat.lt_of_lt_of_le ha hm65)).lt_pow64; clear * - this hw; omega)
      (by rintro (h | h)
          · unfold InRange dEntryAddr OFF_D OFF_DIVTMP at h; clear * - h ha hm65 hw; omega
          · exact not_step1ExportMod_of_lt (by unfold dEntryAddr OFF_D OFF_DIVTMP; clear * - ha hm65 hw; omega) h))
    hmatch

private theorem lllMatchesPure_of_memExcept_divOut {regions : MemoryRegions} {image : Image}
    {k sb m outPtr : Nat} {B_init : Fin k → Fin k → Int} {st : LLLPureState k} {sL sf : State}
    (mem : Step0Mem regions image sb) (hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)
    (hm_k : m ≤ k) (hk65 : k ≤ 65) (hm65 : m ≤ 65)
    (hmem : MemExcept sL sf (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨ InRange a outPtr (outPtr + 8 * k)))
    (hmatch : LLLMatchesPure sb m 1 B_init m st sL) :
    LLLMatchesPure sb m 1 B_init m st sf :=
  lllMatchesPure_congr
    (fun r hr c hc => getS_congr fun w hw => hmem.rdW_eq
      (by have := (mem.bEntry_ok (j := r) (i := c) hk65 (Nat.lt_of_lt_of_le hr hm_k) hc).lt_pow64; clear * - this hw; omega)
      (s1t_not_divOutMod_of_in_ab hdisj_out (by unfold bEntryAddr OFF_PB0; omega)
        (by have hmul := s1t_rk_lt_4225 hk65 (Nat.lt_of_lt_of_le hr hm65) hc; unfold bEntryAddr OFF_PB0 REGION_AB_BYTES; clear * - hmul hw; omega)
        (by have hmul := s1t_rk_lt_4225 hk65 (Nat.lt_of_lt_of_le hr hm65) hc; unfold InRange bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hmul hw; omega)))
    (fun _ r hr => getU_congr fun w hw => hmem.rdW_eq
      (by have := (mem.psiEntry_ok (j := r) (Nat.lt_of_lt_of_le hr hm65)).lt_pow64; clear * - this hw; omega)
      (s1t_not_divOutMod_of_in_ab hdisj_out (by unfold psiEntryAddr OFF_PSI_ARR; omega)
        (by unfold psiEntryAddr OFF_PSI_ARR REGION_AB_BYTES; clear * - hr hm65 hw; omega)
        (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; clear * - hr hm65 hw; omega)))
    (fun a ha b hba => getS_congr fun w hw => hmem.rdW_eq
      (by have := (mem.muTri_ok (i := a) (j := b) (Nat.lt_of_lt_of_le ha hm65) hba).lt_pow64; clear * - this hw; omega)
      (s1t_not_divOutMod_of_in_ab hdisj_out (by unfold muTriAddr OFF_MU; omega)
        (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le ha hm65) hba; unfold muTriAddr OFF_MU REGION_AB_BYTES; clear * - htri hw; omega)
        (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le ha hm65) hba; unfold InRange muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega)))
    (fun a ha => getS_congr fun w hw => hmem.rdW_eq
      (by have := (mem.dEntry_ok (j := a) (Nat.lt_of_lt_of_le ha hm65)).lt_pow64; clear * - this hw; omega)
      (s1t_not_divOutMod_of_in_ab hdisj_out (by unfold dEntryAddr OFF_D; omega)
        (by unfold dEntryAddr OFF_D REGION_AB_BYTES; clear * - ha hm65 hw; omega)
        (by unfold InRange dEntryAddr OFF_D OFF_DIVTMP; clear * - ha hm65 hw; omega)))
    hmatch


/-- **Master Locked `Step1Trial(a0=k, a1=m, a2=outPtr, a3=sb)` Specification (`step1Trial_spec`):**
Exact 3-way outcome (`x10 ∈ {0#64, 1#64, 2#64}`) matching the `#158`–`#160` ABI! -/
theorem step1Trial_det_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k m outPtr sp p maxSwaps ret : Nat} {T : Step1TrialBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {psi_init : Nat → Nat}
    {M_sq S1 G_sqrt : ℚ}
    (hslice : SliceAt image myBase (step1TrialCode myBase T))
    (hT : T.SlicesOk image) (hmy : myBase + 59 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hout : BufOk regions image outPtr k true)
    (hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)
    (hm1 : 1 ≤ m)
    (hsp_val : rdW s0 (sb + OFF_S_P_SHIFT) = BitVec.ofNat 64 sp)
    (hsp_le : sp ≤ 139)
    (P : LLLMathParams m 0 m (2 * sp) 1 p B_init M_sq S1 G_sqrt 1 (fun _ => 1))
    (hM_le : M_sq ≤ (2 : ℚ) ^ 500)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hchol0 : FPCholeskyInvGen B_init (fun a b => getS s0 (muTriAddr sb a b) 7)
      (fun a => getS s0 (dEntryAddr sb a) 14) 0 384 (2 * sp) (136 / 100) (fun _ => 1))
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ M_sq)
    (hrow0 : ∀ r (hr : r < m) (hrk : r < k), rowSqS B_init r hrk (2 * sp) ≤ S1 ^ 2)
    (hB190_0 : ∀ r (hr : r < m) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190)
    (hp_pos : 0 < p) (hp_lt : p < 2 ^ 144)
    (hp_mem : getU s0 (sb + OFF_P_LIMBS) 4 = p)
    (hpsi0 : PsiInv B_init B_init (fun r => getU s0 (psiEntryAddr sb r) 4) psi_init p m)
    (hpsi0_eq : ∀ r < m, getU s0 (psiEntryAddr sb r) 4 = psi_init r)
    (hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ maxSwaps)
    (hT_lt : getU s0 (sb + OFF_T_SQ) 2 < 2 ^ 120)
    (hdet_lt : getU s0 sb 2 < 2 ^ 105)
    (hsTop_pos : 0 < getU s0 (sb + OFF_S_TOP_SQ) 2)
    (hsTop_lt : getU s0 (sb + OFF_S_TOP_SQ) 2 < 2 ^ 124)
    (hN_post : ∀ s_post : State,
      LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m s_post →
      ((p * p * (getU s0 sb 2 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38) < getU s_post (dEntryAddr sb 0) 14 →
      ∀ j < m,
        let N := ((getU s_post (dEntryAddr sb j) 14 * PI_136) / 2 ^ 384) / getU s0 (sb + OFF_S_TOP_SQ) 2
        2 ^ 76 ≤ N ∧ N < 2 ^ 104)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 k)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 sb) :
    let detSq := getU s0 sb 2
    let thresh := ((p * p * (detSq + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)
    let Tsq := getU s0 (sb + OFF_T_SQ) 2
    let sTop := getU s0 (sb + OFF_S_TOP_SQ) 2
    let st0 := lllPureInit B_init psi_init
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (cyStep1Trial k m maxSwaps) (cyStep1Trial k m maxSwaps) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (Step1TrialMod sb k m outPtr) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      ( -- Outcome 2: early HSVP solution `b_0 / p` written to `outPtr`
        (sf.getReg .x10 = 2#64 ∧
          LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
          getU sf (psiEntryAddr sb 0) 4 = 0 ∧
          let v : Nat → Int := fun c => getS sf (bEntryAddr sb k 0 c) 4 / (p : Int)
          (∑ c ∈ Finset.range k, (v c * v c).toNat) ≤ Tsq ∧
          (∀ c < k, (rdW sf (outPtr + 8 * c)).toInt = v c) ∧
          (∃ n st_f, lllPureRun 0 m (2 * sp) 1 p n (.running 0 st0) = .done false st_f ∧
            LLLMatchesPure sb m 1 B_init m st_f sf)) ∨
        -- Outcome 1: `r_min = 1/8` abort (either LLL `D[0] < 2^384` early exit or `D[0] ≤ thresh`)
        (sf.getReg .x10 = 1#64 ∧
          ((LLLEarlyInv sb m (2 * sp) p B_init psi_init M_sq sf ∧
            ∃ n st_f, lllPureRun 0 m (2 * sp) 1 p n (.running 0 st0) = .done true st_f ∧
              LLLMatchesPure sb m 1 B_init 1 st_f sf) ∨
           (LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
            getU sf (dEntryAddr sb 0) 14 ≤ thresh ∧
            (getU sf (psiEntryAddr sb 0) 4 ≠ 0 ∨
              Tsq < ∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (p : Int)) *
                (getS sf (bEntryAddr sb k 0 c) 4 / (p : Int))).toNat) ∧
            ∃ n st_f, lllPureRun 0 m (2 * sp) 1 p n (.running 0 st0) = .done false st_f ∧
              LLLMatchesPure sb m 1 B_init m st_f sf))) ∨
        -- Outcome 0: full Region B export ready for `KleinND` & `BabaiInit`
        (sf.getReg .x10 = 0#64 ∧
          LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
          thresh < getU sf (dEntryAddr sb 0) 14 ∧
          (getU sf (psiEntryAddr sb 0) 4 ≠ 0 ∨
            Tsq < ∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (p : Int)) *
              (getS sf (bEntryAddr sb k 0 c) 4 / (p : Int))).toNat) ∧
          (∃ n st_f, lllPureRun 0 m (2 * sp) 1 p n (.running 0 st0) = .done false st_f ∧
            LLLMatchesPure sb m 1 B_init m st_f sf) ∧
          let Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
          let dsh := dBabaiShift sTop Dfn m
          let M_Klein : Nat → Nat → Int := fun i j => (-(getS sf (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258
          let params : Nat → KleinCoordParam := fun j => step1KleinParam (Dfn j) sTop
          (∀ outZPtr, BufOk regions image outZPtr m true →
            (outZPtr + 8 * m ≤ sb + KLEIN_OFF_M ∨ sb + KLEIN_OFF_QCNT + 32 ≤ outZPtr) →
            KleinNDMemValid regions image sf sb outZPtr m M_Klein params) ∧
          (∀ j r, j < m → r < m →
            if r < j then
              (rdW sf (muBabaiAddr sb m j r)).toInt = (getS sf (muTriAddr sb j r) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
            else rdW sf (muBabaiAddr sb m j r) = 0#64) ∧
          rdW sf (sb + OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dsh ∧
          (∀ j < m, rdW sf (dBabaiAddr sb j) = BitVec.ofNat 64 (Dfn j / 2 ^ dsh) ∧ Dfn j / 2 ^ dsh < 2 ^ 41) ∧
          (2 * sTop * 2 ^ 352) / 2 ^ dsh < 2 ^ 41) ) := by
  intro detSq thresh Tsq sTop st0
  have hsb_lt := mem.hsb_lt
  have hk1 := P.hk1; have hk65 := P.hk65; have hm_k := P.hm_k
  have hm65 : m ≤ 65 := by omega
  have hstk : BufOk regions image (sb + OFF_S0_STK) 23 true :=
    mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
  have hsp_buf : BufOk regions image (sb + OFF_S_P_SHIFT) 1 false :=
    (mem.sub_bufOk (byteOff := OFF_S_P_SHIFT) (words := 1) (by unfold OFF_S_P_SHIFT; omega)
      (by unfold OFF_S_P_SHIFT REGION_AB_BYTES; omega)).toRead
  have hfl : ∀ t < 59, t < (step1TrialCode myBase T).length := fun t ht => by rw [step1TrialCode_length]; exact ht
  have ha_stk : ∀ off : Nat, off < 2048 →
      BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + OFF_S0_STK + off) := fun off ho => by
    rw [sext12_ofNat ho, bv64_add]
  -- Prologue [0..17]
  obtain ⟨p0, rp0, hpc0, hmp0, hx5_0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨p1, rp1, hpc1, hmp1, hx5_1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpc0) hpc0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S0_STK) := by
    rw [hx5_1, hrp0 .x13 (by decide), hx13, hx5_0, lui_val_0C0_s1t, bv64_add]
  obtain ⟨s1, r1, hps1, hws1, hfs1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 16) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpc1) hpc1 hstk (by decide) (by rw [h5_p1]; exact ha_stk 128 (by decide))
  obtain ⟨s2, r2, hps2, hws2, hfs2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 17) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hps1) hps1 hstk (by decide) (by rw [hrs1 .x5, h5_p1]; exact ha_stk 136 (by decide))
  obtain ⟨s3, r3, hps3, hws3, hfs3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 18) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hps2) hps2 hstk (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 144 (by decide))
  obtain ⟨s4, r4, hps4, hws4, hfs4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 19) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hps3) hps3 hstk (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 152 (by decide))
  obtain ⟨s5, r5, hps5, hws5, hfs5, hrs5⟩ := step_sd_buf_ex (regions := regions) (i := 20) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hps4) hps4 hstk (by decide) (by rw [hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 160 (by decide))
  obtain ⟨s6, r6, hps6, hws6, hfs6, hrs6⟩ := step_sd_buf_ex (regions := regions) (i := 21) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hps5) hps5 hstk (by decide) (by rw [hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 168 (by decide))
  obtain ⟨s7, r7, hps7, hws7, hfs7, hrs7⟩ := step_sd_buf_ex (regions := regions) (i := 22) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hps6) hps6 hstk (by decide) (by rw [hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 176 (by decide))
  have hr_s7 : ∀ r, s7.getReg r = p1.getReg r := fun r => (hrs7 r).trans ((hrs6 r).trans ((hrs5 r).trans ((hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans (hrs1 r))))))
  have hr_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
  obtain ⟨q1, rq1, hpq1, hmq1, hx18_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hps7) hps7 (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx19_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpq1) hpq1 (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx20_3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpq2) hpq2 (by decide)
  obtain ⟨q4, rq4, hpq4, hmq4, hx21_4, hrq4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpq3) hpq3 (by decide)
  obtain ⟨q5, rq5, hpq5, hmq5, hx22_5, hrq5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpq4) hpq4 (by decide)
  obtain ⟨q6, rq6, hpq6, hmq6, hx5_6, hrq6⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpq5) hpq5 (by decide)
  obtain ⟨q7, rq7, hpq7, hmq7, hx5_7, hrq7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpq6) hpq6 (by decide)
  have h19_q5 : q5.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq5 .x19 (by decide)).trans ((hrq4 .x19 (by decide)).trans ((hrq3 .x19 (by decide)).trans
      (hx19_2.trans ((hrq1 .x13 (by decide)).trans ((hr_s7 .x13).trans ((hr_p1 .x13 (by decide)).trans hx13))))))
  have h5_q7 : q7.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_7, hrq6 .x19 (by decide), h19_q5, hx5_6, lui_val_465_s1t, bv64_add]
  obtain ⟨q8, rq8, hpq8, hmq8, hx23_8, hrq8⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpq7) hpq7 hsp_buf (by decide)
    (by rw [h5_q7, Nat.mul_zero, Nat.add_zero]; exact s1t_sp_shift_addr sb) (by decide)
  obtain ⟨q9, rq9, hpq9, hmq9, hx23_9, hrq9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpq8) hpq8 (by decide)
  -- Setup LLL args [18..24]
  obtain ⟨a1, ra1, hpa1, hma1, hx10_a1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpq9) hpq9 (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx12_a3, hra3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx13_a4, hra4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx14_a5, hra5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx15_a6, hra6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpa6) hpa6
    (pcAt_jl_small (by omega) (by have := hT.hbLLL; omega)) (by decide)
  have hma7_s7 : a7.mem = s7.mem :=
    hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans
      (hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))))))))))
  have hmem_a7 : MemExcept s0 a7 (fun a => InRange a (sb + OFF_S0_STK + 128) (sb + OFF_S0_STK + 184)) := fun a ha hn => by
    have h1 : rdW a7 a = rdW s7 a := by unfold rdW MachineState.getMem; rw [hma7_s7]
    have h2 : rdW p1 a = rdW s0 a := by unfold rdW MachineState.getMem; rw [hmp1, hmp0]
    rw [h1, hfs7 a ha (by unfold InRange at hn; omega), hfs6 a ha (by unfold InRange at hn; omega),
        hfs5 a ha (by unfold InRange at hn; omega), hfs4 a ha (by unfold InRange at hn; omega),
        hfs3 a ha (by unfold InRange at hn; omega), hfs2 a ha (by unfold InRange at hn; omega),
        hfs1 a ha (by unfold InRange at hn; omega), h2]
  have hq7_sp : rdW q7 (sb + OFF_S_P_SHIFT + 8 * 0) = BitVec.ofNat 64 sp := by
    have h1 : rdW q7 (sb + OFF_S_P_SHIFT) = rdW a7 (sb + OFF_S_P_SHIFT) := by
      unfold rdW MachineState.getMem; rw [hma7_s7, hmq7, hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]
    rw [Nat.mul_zero, Nat.add_zero, h1, hmem_a7.rdW_eq (by have := hsp_buf.lt_pow64; omega)
      (by unfold InRange OFF_S_P_SHIFT OFF_S0_STK; omega), hsp_val]
  have h23_q9 : q9.getReg .x23 = BitVec.ofNat 64 (2 * sp) := by
    rw [hx23_9, hx23_8, hq7_sp, bv64_add]; congr 1; omega
  have ha7_keep : ∀ r, IsCalleeSaved r → r ≠ .x1 → a7.getReg r = q9.getReg r := fun r hr h1 =>
    (hra7 r h1).trans ((hra6 r (s1t_cs_ne hr).2.2.2.2.2.2.2.2).trans ((hra5 r (s1t_cs_ne hr).2.2.2.2.2.2.2.1).trans
      ((hra4 r (s1t_cs_ne hr).2.2.2.2.2.2.1).trans ((hra3 r (s1t_cs_ne hr).2.2.2.2.2.1).trans
        ((hra2 r (s1t_cs_ne hr).2.2.2.2.1).trans (hra1 r (s1t_cs_ne hr).2.2.2.1))))))
  have h18_q9 : q9.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) :=
    (hrq9 .x18 (by decide)).trans ((hrq8 .x18 (by decide)).trans ((hrq7 .x18 (by decide)).trans ((hrq6 .x18 (by decide)).trans
      ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans
        (hx18_1.trans ((hr_s7 .x5).trans h5_p1)))))))))
  have h19_q9 : q9.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq9 .x19 (by decide)).trans ((hrq8 .x19 (by decide)).trans ((hrq7 .x19 (by decide)).trans ((hrq6 .x19 (by decide)).trans h19_q5)))
  have h20_q9 : q9.getReg .x20 = BitVec.ofNat 64 k :=
    (hrq9 .x20 (by decide)).trans ((hrq8 .x20 (by decide)).trans ((hrq7 .x20 (by decide)).trans ((hrq6 .x20 (by decide)).trans
      ((hrq5 .x20 (by decide)).trans ((hrq4 .x20 (by decide)).trans (hx20_3.trans ((hrq2 .x10 (by decide)).trans
        ((hrq1 .x10 (by decide)).trans ((hr_s7 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10))))))))))
  have h21_q9 : q9.getReg .x21 = BitVec.ofNat 64 m :=
    (hrq9 .x21 (by decide)).trans ((hrq8 .x21 (by decide)).trans ((hrq7 .x21 (by decide)).trans ((hrq6 .x21 (by decide)).trans
      ((hrq5 .x21 (by decide)).trans (hx21_4.trans ((hrq3 .x11 (by decide)).trans ((hrq2 .x11 (by decide)).trans
        ((hrq1 .x11 (by decide)).trans ((hr_s7 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11))))))))))
  have h22_q9 : q9.getReg .x22 = BitVec.ofNat 64 outPtr :=
    (hrq9 .x22 (by decide)).trans ((hrq8 .x22 (by decide)).trans ((hrq7 .x22 (by decide)).trans ((hrq6 .x22 (by decide)).trans
      (hx22_5.trans ((hrq4 .x12 (by decide)).trans ((hrq3 .x12 (by decide)).trans ((hrq2 .x12 (by decide)).trans
        ((hrq1 .x12 (by decide)).trans ((hr_s7 .x12).trans ((hr_p1 .x12 (by decide)).trans hx12))))))))))
  have hcs_oth_a7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      a7.getReg r = s0.getReg r := fun r hr h1 h18 h19 h20 h21 h22 h23 =>
    (ha7_keep r hr h1).trans ((hrq9 r h23).trans ((hrq8 r h23).trans ((hrq7 r (s1t_cs_ne hr).1).trans
      ((hrq6 r (s1t_cs_ne hr).1).trans ((hrq5 r h22).trans ((hrq4 r h21).trans ((hrq3 r h20).trans
        ((hrq2 r h19).trans ((hrq1 r h18).trans ((hr_s7 r).trans (hr_p1 r (s1t_cs_ne hr).1)))))))))))
  let savedW : Nat → BitVec 64 := fun i => match i with
    | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19 | 3 => s0.getReg .x20
    | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23
  have hsave_a7 : ∀ i < 7, rdW a7 (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
    have hlt := hstk.lt_pow64
    have : rdW a7 (sb + OFF_S0_STK + 8 * (16 + i)) = rdW s7 (sb + OFF_S0_STK + 8 * (16 + i)) := by
      unfold rdW MachineState.getMem; rw [hma7_s7]
    rw [this]; interval_cases i
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hfs4 _ (by omega) (by omega),
          hfs3 _ (by omega) (by omega), hfs2 _ (by omega) (by omega), hws1, hr_p1 .x1 (by decide), hra]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hfs4 _ (by omega) (by omega),
          hfs3 _ (by omega) (by omega), hws2, hrs1 .x18, hr_p1 .x18 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hfs4 _ (by omega) (by omega),
          hws3, hrs2 .x19, hrs1 .x19, hr_p1 .x19 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hws4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr_p1 .x20 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega),
          hws5, hrs4 .x21, hrs3 .x21, hrs2 .x21, hrs1 .x21, hr_p1 .x21 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hws6, hrs5 .x22, hrs4 .x22, hrs3 .x22, hrs2 .x22, hrs1 .x22, hr_p1 .x22 (by decide)]; rfl
    · rw [hws7, hrs6 .x23, hrs5 .x23, hrs4 .x23, hrs3 .x23, hrs2 .x23, hrs1 .x23, hr_p1 .x23 (by decide)]; rfl
  -- Call 1: fpLLLRange(sb, k, 0, m, 2*sp, 1)
  have hB_a7 : stateToMat sb m B_init a7 = B_init := by
    rw [← hB0_eq]; funext r c; dsimp only [stateToMat]; split_ifs with hr
    · have hrk : r.val * k + c.val < 65 * 65 := by
        have := Nat.mul_le_mul (show r.val + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact getS_congr fun w hw => hmem_a7.rdW_eq
        (by have := (mem.bEntry_ok (j := r.val) (i := c.val) hk65 (by omega) c.isLt).lt_pow64; clear * - this hw; omega)
        (by unfold InRange bEntryAddr OFF_PB0 OFF_S0_STK; clear * - hrk hw; omega)
    · rfl
  have hchol_a7 : FPCholeskyInvGen B_init (fun a b => getS a7 (muTriAddr sb a b) 7)
      (fun a => getS a7 (dEntryAddr sb a) 14) 0 384 (2 * sp) (136 / 100) (fun _ => 1) :=
    ⟨hchol0.hi, hchol0.hdet, hchol0.halpha_ge, hchol0.halpha_le, hchol0.hG_ge1, hchol0.hG_mono, hchol0.hG_big,
      hchol0.hlow0, hchol0.hmu, hchol0.hlov, fun _ h => by omega, fun _ _ h _ => by omega⟩
  have hpsi_a7 : 1 ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU a7 (sb + OFF_P_LIMBS) 4 = p ∧
      PsiInv B_init B_init (fun r => getU a7 (psiEntryAddr sb r) 4) psi_init p m := fun _ => by
    refine ⟨hp_pos, hp_lt, (getU_congr fun w hw => hmem_a7.rdW_eq
      (by have := (mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4) (by unfold OFF_P_LIMBS; omega)
        (by unfold OFF_P_LIMBS REGION_AB_BYTES; omega)).lt_pow64; omega)
      (by unfold InRange OFF_P_LIMBS OFF_S0_STK; omega)).trans hp_mem, ?_⟩
    obtain ⟨_, _, U, hUB, hUpsi⟩ := hpsi0
    refine ⟨hp_pos, hm_k, U, hUB, fun r hr => ?_⟩
    have hpe : getU a7 (psiEntryAddr sb r) 4 = getU s0 (psiEntryAddr sb r) 4 :=
      getU_congr fun w hw => hmem_a7.rdW_eq (by have := (mem.psiEntry_ok (j := r) (by omega)).lt_pow64; omega)
        (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_S0_STK; omega)
    dsimp only; rw [hpe]; exact hUpsi r hr
  have hpsi0_a7 : ∀ r < m, getU a7 (psiEntryAddr sb r) 4 = psi_init r := fun r hr =>
    (getU_congr fun w hw => hmem_a7.rdW_eq (by have := (mem.psiEntry_ok (j := r) (by omega)).lt_pow64; omega)
      (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_S0_STK; omega)).trans (hpsi0_eq r hr)
  obtain ⟨sL, rL, hpL, hmemL, hcsL, hresL⟩ := fpLLLRange_math_det_spec (ret := myBase + 25) hT.hLLL hT.hL hT.hbLLL mem P
    hB_a7 hpsi0_a7 hchol_a7 hgs0 hrow0 hB190_0 hpsi_a7 hpot0 (ret_lt_pow64_of_small (by omega)) hpa7
    hx1_a7
    (by rw [hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1, h19_q9])
    (by rw [hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2, hra1 .x20 (by decide), h20_q9])
    (by rw [hra7 .x12 (by decide), hra6 .x12 (by decide), hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_a3]; decide)
    (by rw [hra7 .x13 (by decide), hra6 .x13 (by decide), hra5 .x13 (by decide), hx13_a4, hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21 (by decide), h21_q9])
    (by rw [hra7 .x14 (by decide), hra6 .x14 (by decide), hx14_a5, hra4 .x23 (by decide), hra3 .x23 (by decide), hra2 .x23 (by decide), hra1 .x23 (by decide), h23_q9])
    (by rw [hra7 .x15 (by decide), hx15_a6]; decide)
  have hsave_sL : ∀ i < 7, rdW sL (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
    rw [hmemL.rdW_eq (by have := hstk.lt_pow64; clear * - this hi; omega)
      (fun h => by have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_PSI_ARR OFF_T_SQ at *; clear * - this hi; omega)]
    exact hsave_a7 i hi
  have hmem_sL_s0 : MemExcept s0 sL (fun a => InRange a (sb + OFF_S0_STK + 128) (sb + OFF_S0_STK + 184) ∨ LLLRangeMod sb k 0 m 1 a) := fun a ha hn => by
    rw [hmemL.rdW_eq ha (fun h => hn (Or.inr h)), hmem_a7.rdW_eq ha (fun h => hn (Or.inl h))]
  have hpro_runs : GuardedRuns regions image s0 a7 25 25 :=
    ((((((((((((((((((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)
  have hrun_sL : GuardedRunsLe regions image s0 sL
      (25 + ((2 * maxSwaps + m) * LLL_ITER_CYC + 100)) (25 + ((2 * maxSwaps + m) * LLL_ITER_CYC + 100)) := by
    simpa only [Nat.sub_zero] using (GuardedRunsLe.of_exact hpro_runs).thenDo rL
  have h18_sL : sL.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) := (hcsL .x18 (by decide)).trans ((ha7_keep .x18 (by decide) (by decide)).trans h18_q9)
  have h19_sL : sL.getReg .x19 = BitVec.ofNat 64 sb := (hcsL .x19 (by decide)).trans ((ha7_keep .x19 (by decide) (by decide)).trans h19_q9)
  have h20_sL : sL.getReg .x20 = BitVec.ofNat 64 k := (hcsL .x20 (by decide)).trans ((ha7_keep .x20 (by decide) (by decide)).trans h20_q9)
  have h21_sL : sL.getReg .x21 = BitVec.ofNat 64 m := (hcsL .x21 (by decide)).trans ((ha7_keep .x21 (by decide) (by decide)).trans h21_q9)
  have h22_sL : sL.getReg .x22 = BitVec.ofNat 64 outPtr := (hcsL .x22 (by decide)).trans ((ha7_keep .x22 (by decide) (by decide)).trans h22_q9)
  have h23_sL : sL.getReg .x23 = BitVec.ofNat 64 (2 * sp) := (hcsL .x23 (by decide)).trans ((ha7_keep .x23 (by decide) (by decide)).trans h23_q9)
  have hcs_oth_sL : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      sL.getReg r = s0.getReg r := fun r hr h1 h18 h19 h20 h21 h22 h23 =>
    (hcsL r hr).trans (hcs_oth_a7 r hr h1 h18 h19 h20 h21 h22 h23)
  -- Branch 25: BNE x10, x0, +26 -> epilogue (51) if LLL early exit
  rcases hresL with ⟨hx10_L, hInvL, nL, stL, hrunL, hmatchL⟩ | ⟨hx10_L, _, hEarlyL, nL, stL, hrunL, hmatchL⟩
  swap
  · -- Early exit: x10 = 1#64 -> branch taken directly to epilogue (51)!
    obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpL) hpL
      (by rw [hx10_L, getReg_x0]; decide)
      (by rw [show (BitVec.ofNat 13 104) = BitVec.ofNat 13 (4 * 26) by decide]; exact s1t_pcAt_br myBase hmy (by decide) (by decide))
    obtain ⟨sf, repi, hpcf, hmf, hx10_f, hcsf⟩ := step1Trial_epilogue hslice hmy mem hret hpb1
      ((hrb1 .x18).trans h18_sL) (fun i hi => by unfold rdW MachineState.getMem; rw [hmb1]; exact hsave_sL i hi)
      (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrb1 r).trans (hcs_oth_sL r hr h1 h18 h19 h20 h21 h22 h23)) hra
    have hmf_sL : sf.mem = sL.mem := hmf.trans hmb1
    have hEarly_sf : LLLEarlyInv sb m (2 * sp) p B_init psi_init M_sq sf := by
      have hB : stateToMat sb m B_init sf = stateToMat sb m B_init sL := by
        funext r c; dsimp only [stateToMat]; split_ifs
        · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sL]
        · rfl
      have hpsi : (fun r => getU sf (psiEntryAddr sb r) 4) = fun r => getU sL (psiEntryAddr sb r) 4 := by
        funext r; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sL]
      dsimp only [LLLEarlyInv] at hEarlyL ⊢; rw [hB, hpsi]; exact hEarlyL
    refine ⟨sf, ((hrun_sL.thenDo (GuardedRunsLe.of_exact rb1)).thenDo (GuardedRunsLe.of_exact repi)).mono
      (by clear * -; unfold cyStep1Trial; omega) (by clear * -; unfold cyStep1Trial; omega),
      hpcf,
      fun a ha hn => by
        have : rdW sf a = rdW sL a := by unfold rdW MachineState.getMem; rw [hmf_sL]
        rw [this]; exact hmem_sL_s0.rdW_eq ha (by
          unfold Step1TrialMod at hn; rintro (h | h)
          · exact hn (Or.inl (by unfold InRange at h ⊢; omega))
          · exact hn (Or.inr (Or.inl h))),
      hcsf, Or.inr (Or.inl ⟨hx10_f.trans ((hrb1 .x10).trans hx10_L), Or.inl ⟨hEarly_sf, nL, stL, hrunL, lllMatchesPure_of_mem_eq hmf_sL.symm hmatchL⟩⟩)⟩
  -- Normal LLL completion (x10 = 0#64): branch 25 not taken -> check psi[0] == 0 [26..35]
  obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpL) hpL
    (by rw [hx10_L, getReg_x0])
  obtain ⟨c1, rc1, hpc1', hmc1, hx5_c1, hrc1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpb0) hpb0 (by decide)
  obtain ⟨c2, rc2, hpc2', hmc2, hx5_c2, hrc2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpc1') hpc1' (by decide)
  have h5_c2 : c2.getReg .x5 = BitVec.ofNat 64 (sb + 0x464000) := by
    rw [hx5_c2, hrc1 .x19 (by decide), hrb0 .x19, h19_sL, hx5_c1, lui_val_464_s1t, bv64_add]
  have hpsi0_buf : BufOk regions image (sb + OFF_PSI_ARR) 4 false := by
    have h := (mem.psiEntry_ok (j := 0) (by decide)).toRead
    rwa [psiEntryAddr, Nat.mul_zero, Nat.add_zero] at h
  have ha_psi : ∀ i < 4, BitVec.ofNat 64 (sb + 0x464000) + signExtend12 (BitVec.ofNat 12 (32 + 8 * i)) =
      BitVec.ofNat 64 (sb + OFF_PSI_ARR + 8 * i) := fun i hi => by
    have hse : signExtend12 (BitVec.ofNat 12 (32 + 8 * i)) = BitVec.ofNat 64 (32 + 8 * i) := by interval_cases i <;> decide
    rw [hse, bv64_add]; exact congrArg (BitVec.ofNat 64) (by unfold OFF_PSI_ARR; clear * - hi; omega)
  obtain ⟨c3, rc3, hpc3', hmc3, hx6_c3, hrc3⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpc2') hpc2' hpsi0_buf (by decide) (by rw [h5_c2]; exact ha_psi 0 (by decide)) (by decide)
  obtain ⟨c4, rc4, hpc4', hmc4, hx7_c4, hrc4⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpc3') hpc3' hpsi0_buf (by decide) (by rw [hrc3 .x5 (by decide), h5_c2]; exact ha_psi 1 (by decide)) (by decide)
  obtain ⟨c5, rc5, hpc5', hmc5, hx6_c5, hrc5⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpc4') hpc4' (by decide)
  obtain ⟨c6, rc6, hpc6', hmc6, hx7_c6, hrc6⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpc5') hpc5' hpsi0_buf (by decide) (by rw [hrc5 .x5 (by decide), hrc4 .x5 (by decide), hrc3 .x5 (by decide), h5_c2]; exact ha_psi 2 (by decide)) (by decide)
  obtain ⟨c7, rc7, hpc7', hmc7, hx6_c7, hrc7⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpc6') hpc6' (by decide)
  obtain ⟨c8, rc8, hpc8', hmc8, hx7_c8, hrc8⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpc7') hpc7' hpsi0_buf (by decide) (by rw [hrc7 .x5 (by decide), hrc6 .x5 (by decide), hrc5 .x5 (by decide), hrc4 .x5 (by decide), hrc3 .x5 (by decide), h5_c2]; exact ha_psi 3 (by decide)) (by decide)
  obtain ⟨c9, rc9, hpc9', hmc9, hx6_c9, hrc9⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpc8') hpc8' (by decide)
  have hmc9_sL : c9.mem = sL.mem := hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmb0))))))))
  have hcs_c9 : ∀ r, IsCalleeSaved r → c9.getReg r = sL.getReg r := fun r hr =>
    (hrc9 r (s1t_cs_ne hr).2.1).trans ((hrc8 r (s1t_cs_ne hr).2.2.1).trans ((hrc7 r (s1t_cs_ne hr).2.1).trans
      ((hrc6 r (s1t_cs_ne hr).2.2.1).trans ((hrc5 r (s1t_cs_ne hr).2.1).trans ((hrc4 r (s1t_cs_ne hr).2.2.1).trans
        ((hrc3 r (s1t_cs_ne hr).2.1).trans ((hrc2 r (s1t_cs_ne hr).1).trans ((hrc1 r (s1t_cs_ne hr).1).trans (hrb0 r)))))))))
  have hx6_or : c9.getReg .x6 =
      ((rdW sL (sb + OFF_PSI_ARR + 8 * 0) ||| rdW sL (sb + OFF_PSI_ARR + 8 * 1)) |||
        rdW sL (sb + OFF_PSI_ARR + 8 * 2)) ||| rdW sL (sb + OFF_PSI_ARR + 8 * 3) := by
    have hrw : ∀ s', s'.mem = sL.mem → ∀ a, rdW s' a = rdW sL a := fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
    rw [hx6_c9, hx7_c8, hrc8 .x6 (by decide), hx6_c7, hx7_c6, hrc6 .x6 (by decide), hx6_c5, hx7_c4, hrc4 .x6 (by decide), hx6_c3]
    rw [hrw c2 (hmc2.trans (hmc1.trans hmb0)), hrw c3 (hmc3.trans (hmc2.trans (hmc1.trans hmb0))),
        hrw c5 (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmb0))))),
        hrw c7 (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmb0)))))))]
  have hrun_c9 := hrun_sL.thenDo (GuardedRunsLe.of_exact
    (((((((((rb0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9))
  -- Helper for steps 3 & 4 starting from ANY state `sR` at pc = `myBase + 43` that matches `sL` outside `OFF_DIVTMP`!
  -- Now branch 35: BNE x6, x0, +8 -> rminGate (43) if psi[0] != 0
  by_cases hpsi_z : getU sL (psiEntryAddr sb 0) 4 = 0
  · -- psi[0] == 0 -> branch 35 NOT taken -> call step1DivCheck(sb, k, outPtr) [36..42]
    have hx6_z : c9.getReg .x6 = 0#64 := by
      rw [hx6_or]; exact (s1t_getU_four_eq_zero_iff_or sL (sb + OFF_PSI_ARR)).mp (by unfold psiEntryAddr at hpsi_z; simpa only [Nat.mul_zero, Nat.add_zero] using hpsi_z)
    obtain ⟨d0, rd0, hpd0, hmd0, hrd0⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpc9') hpc9' (by rw [hx6_z, getReg_x0])
    obtain ⟨d1, rd1, hpd1, hmd1, hx10_d1, hrd1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpd0) hpd0 (by decide)
    obtain ⟨d2, rd2, hpd2, hmd2, hx11_d2, hrd2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpd1) hpd1 (by decide)
    obtain ⟨d3, rd3, hpd3, hmd3, hx12_d3, hrd3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpd2) hpd2 (by decide)
    obtain ⟨d4, rd4, hpd4, hmd4, hx1_d4, hrd4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpd3) hpd3
      (pcAt_jl_small (by clear * - hmy; omega) (by have := hT.hbDivCheck; clear * - this; omega)) (by decide)
    have hmd4_sL : d4.mem = sL.mem := hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hmd0.trans hmc9_sL))))
    have hp_d4 : getU d4 (sb + OFF_P_LIMBS) 4 = p :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4_sL]).trans (hInvL.2.2.2.2.2.2.2 (by decide)).2.2.1
    have hT_d4 : getU d4 (sb + OFF_T_SQ) 2 = Tsq :=
      getU_congr fun w hw => by
        have h1 : rdW d4 (sb + OFF_T_SQ + 8 * w) = rdW sL (sb + OFF_T_SQ + 8 * w) := by unfold rdW MachineState.getMem; rw [hmd4_sL]
        have hlt64 : sb + OFF_T_SQ + 8 * w < 2 ^ 64 := by
          have := (mem.sub_bufOk (byteOff := OFF_T_SQ) (words := 2) (by clear * -; unfold OFF_T_SQ; omega) (by clear * -; unfold OFF_T_SQ REGION_AB_BYTES; omega)).lt_pow64
          clear * - this hw; omega
        rw [h1, hmem_sL_s0.rdW_eq hlt64
          (by rintro (h | h)
              · unfold InRange OFF_T_SQ OFF_S0_STK at h; clear * - h hw; omega
              · have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_PSI_ARR OFF_T_SQ at this; clear * - this hw; omega)]
    have hb_d4 : ∀ c < k, -(2 ^ 250 : Int) ≤ getS d4 (bEntryAddr sb k 0 c) 4 ∧ getS d4 (bEntryAddr sb k 0 c) 4 < (2 ^ 250 : Int) := fun c hc => by
      have h190 := hInvL.2.2.2.2.2.1 0 hm1 hk1 ⟨c, hc⟩
      have hmat0 : stateToMat sb m B_init sL ⟨0, hk1⟩ ⟨c, hc⟩ = getS d4 (bEntryAddr sb k 0 c) 4 := by
        dsimp only [stateToMat]; rw [if_pos (Nat.lt_of_lt_of_le (by decide) hm1)]
        exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4_sL]
      rw [hmat0] at h190
      have hq : |(getS d4 (bEntryAddr sb k 0 c) 4 : ℚ)| < (2 : ℚ) ^ 250 :=
        lt_of_le_of_lt h190 (pow_lt_pow_right₀ (by norm_num) (by decide))
      exact s1t_int_bounds_of_rat_abs_lt_two_pow hq
    obtain ⟨sD, rD, hpD, hmemD, hcsD, hokD, hnoD⟩ := step1DivCheck_spec (ret := myBase + 40) hT.hDivCheck hT.hL.hB hT.hbDivCheck
      mem hout hdisj_out hk1 hk65 (by rw [hp_d4]; exact hp_pos) (by rw [hp_d4]; exact hp_lt) hb_d4
      (by rw [hT_d4]; exact hT_lt) (ret_lt_pow64_of_small (by clear * - hmy; omega)) hpd4 hx1_d4
      (by rw [hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide), hx10_d1, hrd0 .x19, hcs_c9 .x19 (by decide), h19_sL])
      (by rw [hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2, hrd1 .x20 (by decide), hrd0 .x20, hcs_c9 .x20 (by decide), h20_sL])
      (by rw [hrd4 .x12 (by decide), hx12_d3, hrd2 .x22 (by decide), hrd1 .x22 (by decide), hrd0 .x22, hcs_c9 .x22 (by decide), h22_sL])
    have hcs_sD : ∀ r, IsCalleeSaved r → r ≠ .x1 → sD.getReg r = sL.getReg r := fun r hr h1 =>
      (hcsD r hr).trans ((hrd4 r h1).trans ((hrd3 r (s1t_cs_ne hr).2.2.2.2.2.1).trans
        ((hrd2 r (s1t_cs_ne hr).2.2.2.2.1).trans ((hrd1 r (s1t_cs_ne hr).2.2.2.1).trans ((hrd0 r).trans (hcs_c9 r hr))))))
    have hrun_sD := (hrun_c9.thenDo (GuardedRunsLe.of_exact ((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4))).thenDo rD
    set v0 : Nat → Int := fun c => getS d4 (bEntryAddr sb k 0 c) 4 / (p : Int)
    set nSq : Nat := ∑ c ∈ Finset.range k, (v0 c * v0 c).toNat
    by_cases hleT : nSq ≤ Tsq
    · -- Early HSVP solution! x10 = 1 -> branch 40 NOT taken -> x10 = 2 -> JAL to epilogue (51)!
      obtain ⟨hx10_D, hout_D⟩ := hokD (by simpa only [hp_d4, hT_d4] using hleT)
      obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpD) hpD
        (by rw [hx10_D, getReg_x0]; decide)
      obtain ⟨w1, rw1, hpw1, hmw1, hx10_w1, hrw1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpw0) hpw0 (by decide)
      obtain ⟨w2, rw2, hpw2, hmw2, hrw2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) (by simpa only [Nat.add_assoc] using hpw1)) (by simpa only [Nat.add_assoc] using hpw1)
        (by rw [show (BitVec.ofNat 21 36) = BitVec.ofNat 21 (4 * 9) by decide]; exact s1t_pcAt_j myBase hmy (idx := 42) (k := 9) (by decide) (by decide))
      have hmw2_sD : w2.mem = sD.mem := hmw2.trans (hmw1.trans hmw0)
      have hmem_sD_sL : MemExcept sL sD (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨ InRange a outPtr (outPtr + 8 * k)) := fun a ha hn => by
        have h1 : rdW d4 a = rdW sL a := by unfold rdW MachineState.getMem; rw [hmd4_sL]
        rw [hmemD.rdW_eq ha (fun h => hn (by rcases h with h | ⟨_, h⟩; exact Or.inl h; exact Or.inr h)), h1]
      have hsave_w2 : ∀ i < 7, rdW w2 (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
        have h1 : rdW w2 (sb + OFF_S0_STK + 8 * (16 + i)) = rdW sD (sb + OFF_S0_STK + 8 * (16 + i)) := by unfold rdW MachineState.getMem; rw [hmw2_sD]
        rw [h1, hmem_sD_sL.rdW_eq (by have := hstk.lt_pow64; clear * - this hi; omega)
          (s1t_not_divOutMod_of_in_ab hdisj_out
            (by unfold OFF_S0_STK; clear * -; omega)
            (by unfold OFF_S0_STK REGION_AB_BYTES; clear * - hi; omega)
            (by unfold InRange OFF_S0_STK OFF_DIVTMP; clear * - hi; omega))]
        exact hsave_sL i hi
      have hcs_w2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → w2.getReg r = sL.getReg r := fun r hr h1 =>
        (hrw2 r).trans ((hrw1 r (s1t_cs_ne hr).2.2.2.1).trans ((hrw0 r).trans (hcs_sD r hr h1)))
      obtain ⟨sf, repi, hpcf, hmf, hx10_f, hcsf⟩ := step1Trial_epilogue hslice hmy mem hret hpw2
        ((hcs_w2 .x18 (by decide) (by decide)).trans h18_sL) hsave_w2
        (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs_w2 r hr h1).trans (hcs_oth_sL r hr h1 h18 h19 h20 h21 h22 h23)) hra
      have hmf_sD : sf.mem = sD.mem := hmf.trans hmw2_sD
      have hmem_sf_sL : MemExcept sL sf (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨ InRange a outPtr (outPtr + 8 * k)) := fun a ha hn => by
        have h1 : rdW sf a = rdW sD a := by unfold rdW MachineState.getMem; rw [hmf_sD]
        rw [h1, hmem_sD_sL.rdW_eq ha hn]
      have hp_buf2 := mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4) (by clear * -; unfold OFF_P_LIMBS; omega) (by clear * -; unfold OFF_P_LIMBS REGION_AB_BYTES; omega)
      have hInv_sf : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf :=
        s1t_lllMathInv_congr
          (fun r hr c hc => getS_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := (mem.bEntry_ok (j := r) (i := c) hk65 (Nat.lt_of_lt_of_le hr hm_k) hc).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold bEntryAddr OFF_PB0; clear * -; omega)
              (by have hmul := s1t_rk_lt_4225 hk65 (Nat.lt_of_lt_of_le hr hm65) hc
                  unfold bEntryAddr OFF_PB0 REGION_AB_BYTES; clear * - hmul hw; omega)
              (by have hmul := s1t_rk_lt_4225 hk65 (Nat.lt_of_lt_of_le hr hm65) hc
                  unfold InRange bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hmul hw; omega)))
          (fun a ha b hba => getS_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := (mem.muTri_ok (i := a) (j := b) (Nat.lt_of_lt_of_le ha hm65) hba).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold muTriAddr OFF_MU; clear * -; omega)
              (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le ha hm65) hba
                  unfold muTriAddr OFF_MU REGION_AB_BYTES; clear * - htri hw; omega)
              (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le ha hm65) hba
                  unfold InRange muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega)))
          (fun a ha => getS_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := (mem.dEntry_ok (j := a) (Nat.lt_of_lt_of_le ha hm65)).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold dEntryAddr OFF_D; clear * -; omega)
              (by unfold dEntryAddr OFF_D REGION_AB_BYTES; clear * - ha hm65 hw; omega)
              (by unfold InRange dEntryAddr OFF_D OFF_DIVTMP; clear * - ha hm65 hw; omega)))
          (getU_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := hp_buf2.lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold OFF_P_LIMBS; clear * -; omega)
              (by unfold OFF_P_LIMBS REGION_AB_BYTES; clear * - hw; omega)
              (by unfold InRange OFF_P_LIMBS OFF_DIVTMP; clear * - hw; omega)))
          (fun r hr => getU_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := (mem.psiEntry_ok (j := r) (Nat.lt_of_lt_of_le hr hm65)).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold psiEntryAddr OFF_PSI_ARR; clear * -; omega)
              (by unfold psiEntryAddr OFF_PSI_ARR REGION_AB_BYTES; clear * - hr hm65 hw; omega)
              (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; clear * - hr hm65 hw; omega)))
          hInvL
      have hpsi_sf : getU sf (psiEntryAddr sb 0) 4 = 0 :=
        (getU_congr fun w hw => hmem_sf_sL.rdW_eq (by have := (mem.psiEntry_ok (j := 0) (by decide)).lt_pow64; clear * - this hw; omega)
          (s1t_not_divOutMod_of_in_ab hdisj_out
            (by unfold psiEntryAddr OFF_PSI_ARR; clear * -; omega)
            (by unfold psiEntryAddr OFF_PSI_ARR REGION_AB_BYTES; clear * - hw; omega)
            (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; clear * - hw; omega))).trans hpsi_z
      have hb0_sf : ∀ c < k, getS sf (bEntryAddr sb k 0 c) 4 = getS d4 (bEntryAddr sb k 0 c) 4 := fun c hc =>
        getS_congr fun w hw => by
          rw [hmem_sf_sL.rdW_eq (by have := (mem.bEntry_ok (j := 0) (i := c) hk65 hk1 hc).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold bEntryAddr OFF_PB0; clear * -; omega)
              (by unfold bEntryAddr OFF_PB0 REGION_AB_BYTES; clear * - hc hk65 hw; omega)
              (by unfold InRange bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hc hk65 hw; omega))]
          unfold rdW MachineState.getMem; rw [hmd4_sL]
      refine ⟨sf, ((hrun_sD.thenDo (GuardedRunsLe.of_exact ((rw0.thenDo rw1).thenDo rw2))).thenDo (GuardedRunsLe.of_exact repi)).mono
        (by clear * -; unfold cyStep1Trial; omega) (by clear * -; unfold cyStep1Trial; omega),
        hpcf,
        fun a ha hn => by
          rw [hmem_sf_sL.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inr (Or.inr (Or.inr (Or.inl (s1t_inRange_sub h1 le_rfl (by clear * -; omega))))))) (fun h2 => hn (Or.inr (Or.inr (Or.inr (Or.inr h2)))))),
              hmem_sL_s0.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inl (s1t_inRange_sub h1 (by clear * -; omega) le_rfl))) (fun h2 => hn (Or.inr (Or.inl h2))))],
        hcsf, Or.inl ⟨hx10_f.trans ((hrw2 .x10).trans (by rw [hx10_w1]; decide)), hInv_sf, hpsi_sf, ?_, ?_, nL, stL, hrunL, lllMatchesPure_of_memExcept_divOut mem hdisj_out hm_k hk65 hm65 hmem_sf_sL hmatchL⟩⟩
      · have hsum_eq : (∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (p : Int)) * (getS sf (bEntryAddr sb k 0 c) 4 / (p : Int))).toNat) = nSq :=
          Finset.sum_congr rfl fun c hc => by rw [hb0_sf c (Finset.mem_range.mp hc)]
        rw [hsum_eq]; exact hleT
      · intro c hc
        have h1 : rdW sf (outPtr + 8 * c) = rdW sD (outPtr + 8 * c) := by unfold rdW MachineState.getMem; rw [hmf_sD]
        dsimp only; rw [h1, hb0_sf c hc, ← hp_d4]; exact hout_D c hc
    · -- normSq > T_sq -> x10 = 0 -> branch 40 taken to rminGate (43)!
      have hx10_D := hnoD (by simpa only [hp_d4, hT_d4] using (Nat.lt_of_not_ge hleT))
      obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpD) hpD
        (by rw [hx10_D, getReg_x0])
        (by rw [show (BitVec.ofNat 13 12) = BitVec.ofNat 13 (4 * 3) by decide]; exact s1t_pcAt_br myBase hmy (idx := 40) (k := 3) (by decide) (by decide))
      obtain ⟨sf, rsf, hpcf, hmemsf, hmem_sf_sL, hcsf, hres⟩ := step1Trial_tail_det (outPtr := outPtr) (maxSwaps := maxSwaps) hslice hT hmy mem hm1 hm_k hk65 hm65 hsp_le hM_le hp_lt hp_mem hdet_lt hsTop_pos hsTop_lt hN_post hret hra hInvL hmem_sL_s0 h18_sL h19_sL h21_sL h23_sL hsave_sL hcs_oth_sL
        (hrun_sD.thenDo (GuardedRunsLe.of_exact rw0)) (by clear * -; omega) hpw0
        (fun r hr h1 => (hrw0 r).trans (hcs_sD r hr h1))
        (fun a ha hn => by
          have h1 : rdW w0 a = rdW sD a := by unfold rdW MachineState.getMem; rw [hmw0]
          have h2 : rdW d4 a = rdW sL a := by unfold rdW MachineState.getMem; rw [hmd4_sL]
          rw [h1, hmemD.rdW_eq ha (by rintro (h | ⟨hle, _⟩); exact hn h; rw [hp_d4, hT_d4] at hle; exact hleT hle), h2])
      have hmatch_sf := lllMatchesPure_of_memExcept_divExport mem hm_k hk65 hm65 hmem_sf_sL hmatchL
      have hgtT_sf : Tsq < ∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (p : Int)) *
          (getS sf (bEntryAddr sb k 0 c) 4 / (p : Int))).toNat := by
        have hb0_eq : ∀ c < k, getS sf (bEntryAddr sb k 0 c) 4 = getS d4 (bEntryAddr sb k 0 c) 4 := fun c hc =>
          getS_congr fun w hw => by
            rw [hmem_sf_sL.rdW_eq (by have := (mem.bEntry_ok (j := 0) (i := c) hk65 hk1 hc).lt_pow64; clear * - this hw; omega)
              (by have hmul := s1t_rk_lt_4225 (r := 0) hk65 (by decide) hc
                  rintro (h | h)
                  · unfold InRange bEntryAddr OFF_PB0 OFF_DIVTMP at h; clear * - h hmul hw; omega
                  · exact not_step1ExportMod_of_lt (by unfold bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hmul hw; omega) h)]
            unfold rdW MachineState.getMem; rw [hmd4_sL]
        have hsum_eq : (∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (p : Int)) *
            (getS sf (bEntryAddr sb k 0 c) 4 / (p : Int))).toNat) = nSq :=
          Finset.sum_congr rfl fun c hc => by rw [hb0_eq c (Finset.mem_range.mp hc)]
        rw [hsum_eq]; exact Nat.lt_of_not_ge hleT
      refine ⟨sf, rsf, hpcf, hmemsf, hcsf, Or.inr ?_⟩
      rcases hres with ⟨hx10_1, hInv_f, hD0_f⟩ | ⟨hx10_0, hInv_f, hD0_f, hK, hMu, hSh, hDB, hCs⟩
      · exact Or.inl ⟨hx10_1, Or.inr ⟨hInv_f, hD0_f, Or.inr hgtT_sf, nL, stL, hrunL, hmatch_sf⟩⟩
      · exact Or.inr ⟨hx10_0, hInv_f, hD0_f, Or.inr hgtT_sf, ⟨nL, stL, hrunL, hmatch_sf⟩, hK, hMu, hSh, hDB, hCs⟩
  · -- psi[0] != 0 -> branch 35 taken directly to rminGate (43)!
    have hx6_nz : c9.getReg .x6 ≠ 0#64 := fun h => hpsi_z (by
      unfold psiEntryAddr; rw [Nat.mul_zero, Nat.add_zero]
      exact (s1t_getU_four_eq_zero_iff_or sL (sb + OFF_PSI_ARR)).mpr (hx6_or ▸ h))
    have hpc9_35 : c9.pc = pcAt (myBase + 35) := by simpa only [Nat.add_assoc] using hpc9'
    obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpc9_35) hpc9_35
      (by rw [getReg_x0]; exact hx6_nz)
      (by rw [show (BitVec.ofNat 13 32) = BitVec.ofNat 13 (4 * 8) by decide]; exact s1t_pcAt_br myBase hmy (idx := 35) (k := 8) (by decide) (by decide))
    obtain ⟨sf, rsf, hpcf, hmemsf, hmem_sf_sL, hcsf, hres⟩ := step1Trial_tail_det (outPtr := outPtr) (maxSwaps := maxSwaps) hslice hT hmy mem hm1 hm_k hk65 hm65 hsp_le hM_le hp_lt hp_mem hdet_lt hsTop_pos hsTop_lt hN_post hret hra hInvL hmem_sL_s0 h18_sL h19_sL h21_sL h23_sL hsave_sL hcs_oth_sL
      (hrun_c9.thenDo (GuardedRunsLe.of_exact rw0)) (by clear * -; omega) hpw0
      (fun r hr _ => (hrw0 r).trans (hcs_c9 r hr))
      (fun a _ _ => by unfold rdW MachineState.getMem; rw [hmw0, hmc9_sL])
    have hmatch_sf := lllMatchesPure_of_memExcept_divExport mem hm_k hk65 hm65 hmem_sf_sL hmatchL
    have hpsi_nz_sf : getU sf (psiEntryAddr sb 0) 4 ≠ 0 := by
      have hpeq : getU sf (psiEntryAddr sb 0) 4 = getU sL (psiEntryAddr sb 0) 4 :=
        getU_congr fun w hw => hmem_sf_sL.rdW_eq
          (by have := (mem.psiEntry_ok (j := 0) (by decide)).lt_pow64; clear * - this hw; omega)
          (by rintro (h | h)
              · unfold InRange psiEntryAddr OFF_PSI_ARR OFF_DIVTMP at h; clear * - h hw; omega
              · exact not_step1ExportMod_of_psi_p hm65
                  (by unfold psiEntryAddr OFF_PSI_ARR OFF_P_LIMBS; clear * - hw; omega)
                  (by unfold psiEntryAddr OFF_PSI_ARR OFF_T_SQ; clear * - hw; omega) h)
      rw [hpeq]; exact hpsi_z
    refine ⟨sf, rsf, hpcf, hmemsf, hcsf, Or.inr ?_⟩
    rcases hres with ⟨hx10_1, hInv_f, hD0_f⟩ | ⟨hx10_0, hInv_f, hD0_f, hK, hMu, hSh, hDB, hCs⟩
    · exact Or.inl ⟨hx10_1, Or.inr ⟨hInv_f, hD0_f, Or.inl hpsi_nz_sf, nL, stL, hrunL, hmatch_sf⟩⟩
    · exact Or.inr ⟨hx10_0, hInv_f, hD0_f, Or.inl hpsi_nz_sf, ⟨nL, stL, hrunL, hmatch_sf⟩, hK, hMu, hSh, hDB, hCs⟩


end Submission.Step0
