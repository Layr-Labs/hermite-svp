import Submission.Tower.FullStep1ValidSub

/-!
# Step 1 `.abort` Validity & `.ready` Klein Parameter Validity (`FullStep1ValidKlein`)

First half of the Step-1 pure-math validity bridge (kept modular & `≤ 850` lines):
1. **Certified Helpers:** `prothPrime_pos_sp`, `s0Light_ge_2pow32`, `s0Light_over_bNum_ge_531`,
   `two_pow_neg192_le_1e6`, `eight_pow_div_384_le_192`, `int_round_ediv_err`,
   `step1KleinParam_fields`, `dBabaiMaxBit_eq_top_or_D`.
2. **`.abort` Validity (`step1Abort_valid`):** Extracts nonzero `y ∈ M_0(zOfPsi psiZ)` with
   `‖(1/p) · B_norm y‖² ≤ (1251/10000)²`, excluding `p ∣ U[0, m-1]` in both early-exit and
   `r_min`-abort branches.
3. **`.ready` Klein Validity (`step1Ready_klein_valid`):** Constructs `KleinNDParamValid m M_k P_k`,
   the `s0_real` bracket `√(999/1000) · s0 ≤ s0_real ≤ √(1001/1000) · s0`, and
   `531/100 ≤ (s_top / r j)²` across all 26 dimensions `40 ≤ m ≤ 65`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators Matrix
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Babai Submission.Klein
open Submission.Math.ProthPrimes Submission.Math.SuperlatticeStep1
open Submission.Math.GaussianPoisson Submission.Math.Klein1D Submission.Math.KleinND
open Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Small Certified Numerical & Arithmetic Helpers
-- =====================================================================

theorem prothPrime_pos_sp {pIdx : Nat} (hpIdx : pIdx < 144) :
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let sp := Nat.log2 e.val - 3
    0 < e.val ∧ 5 ≤ sp ∧ sp ≤ 139 ∧ 2 ^ (sp + 3) ≤ e.val ∧ e.val < 2 ^ (sp + 4) := by
  have he_eq : prothPrimeTable.getD pIdx ⟨1, 6, 3⟩ =
      prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx) := by
    simp only [List.getD, List.getElem?_eq_getElem (by rw [prothPrimeTable_length]; exact hpIdx), Option.getD_some]
  have hb := prothTable_entry_bounds ⟨pIdx, hpIdx⟩; dsimp only at hb
  rw [he_eq]
  set pv := (prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)).val
  have hp_pos : 0 < pv := hb.2.2.2.2.2.1
  have hsp_lo : 5 ≤ Nat.log2 pv - 3 := hb.2.2.2.2.2.2.1
  have hsp_hi : Nat.log2 pv - 3 ≤ 139 := hb.2.2.2.2.2.2.2
  have hlog_ge : 8 ≤ Nat.log2 pv := by omega
  refine ⟨hp_pos, hsp_lo, hsp_hi, ?_, ?_⟩
  · have h := Nat.log2_self_le hp_pos.ne'
    rwa [show Nat.log2 pv = (Nat.log2 pv - 3) + 3 by omega] at h
  · have h := Nat.lt_log2_self (n := pv)
    rwa [show Nat.log2 pv + 1 = (Nat.log2 pv - 3) + 4 by omega] at h

theorem s0Light_ge_2pow32 {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65) :
    2 ^ 32 ≤ (dimParams m).s0LightFp32 := by
  have hall : (List.range 26).all (fun i => decide (2 ^ 32 ≤ (dimParams (40 + i)).s0LightFp32)) = true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp hall (m - 40) (List.mem_range.mpr (by omega)))
  rwa [show 40 + (m - 40) = m by omega] at h

/-- Certified bound across all 26 dimensions `40 ≤ m ≤ 65`:
`(s_top / r_j)^2 ≥ 531 / 100 = 5.31 > (23/10)^2 = 5.29`! -/
theorem s0Light_over_bNum_ge_531 {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65) :
    1000 * 531 * ((dimEntry m).bNum : ℝ) ^ 2 * ((2 : ℝ) ^ 32) ^ 2 ≤
      100 * 128 * 999 * ((dimParams m).s0LightFp32 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 := by
  have hall : (List.range 26).all (fun i =>
      decide (1000 * 531 * (dimEntry (40 + i)).bNum ^ 2 * (2 ^ 32) ^ 2 ≤
        100 * 128 * 999 * (dimParams (40 + i)).s0LightFp32 ^ 2 * 10000 ^ 2)) = true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp hall (m - 40) (List.mem_range.mpr (by omega)))
  rw [show 40 + (m - 40) = m by omega] at h
  exact_mod_cast h

theorem two_pow_neg192_le_1e6 : (2 : ℝ) ^ (-192 : ℤ) ≤ (1 : ℝ) / 10 ^ 6 := by
  rw [zpow_neg, show (192 : ℤ) = (192 : Nat) from rfl, zpow_natCast, ← one_div,
      one_div_le_one_div (by positivity) (by norm_num)]
  have h1 : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
  exact h1.trans (pow_le_pow_right₀ (by norm_num) (by decide : 20 ≤ 192))

theorem eight_pow_div_384_le_192 {j : Nat} (hj : j < 65) :
    (8 : ℝ) ^ j / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ (-192 : ℤ) := by
  have h8 : (8 : ℝ) ^ j ≤ (2 : ℝ) ^ 192 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (div_le_div_of_nonneg_right h8 (by positivity)).trans_eq (by
    rw [← zpow_natCast (2 : ℝ) 192, ← zpow_natCast (2 : ℝ) 384, ← zpow_sub₀ (by norm_num)]; congr 1)

theorem int_round_ediv_err (x : ℤ) (k : ℕ) :
    |(((x + (2 : ℤ) ^ k) / (2 : ℤ) ^ (k + 1) : ℤ) : ℝ) - (x : ℝ) / (2 : ℝ) ^ (k + 1)| ≤ 1 / 2 := by
  set d : ℤ := (2 : ℤ) ^ (k + 1)
  have hd_pos : (0 : ℤ) < d := by positivity
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hhalf : (2 : ℤ) ^ k * 2 = d := by dsimp only [d]; rw [pow_succ]
  set q : ℤ := (x + (2 : ℤ) ^ k) / d
  set r : ℤ := (x + (2 : ℤ) ^ k) % d
  have hsplit : x + (2 : ℤ) ^ k = d * q + r := (Int.mul_ediv_add_emod _ d).symm
  have hr0 : (0 : ℤ) ≤ r := Int.emod_nonneg _ hd_pos.ne'
  have hr_lt : r < d := Int.emod_lt_of_pos _ hd_pos
  have hdiff_Z : d * q - x = (2 : ℤ) ^ k - r := by linarith only [hsplit]
  have hdiff_R : (q : ℝ) - (x : ℝ) / (d : ℝ) = (((2 : ℤ) ^ k - r : ℤ) : ℝ) / (d : ℝ) := by
    have hcast : (d : ℝ) * (q : ℝ) - (x : ℝ) = (((2 : ℤ) ^ k - r : ℤ) : ℝ) := by exact_mod_cast hdiff_Z
    field_simp [hdR_pos.ne']; linarith only [hcast]
  have habs_Z : |(2 : ℤ) ^ k - r| * 2 ≤ d := by
    have h1 : -d ≤ ((2 : ℤ) ^ k - r) * 2 := by linarith only [hhalf, hr_lt]
    have h2 : ((2 : ℤ) ^ k - r) * 2 ≤ d := by linarith only [hhalf, hr0]
    rw [show |(2 : ℤ) ^ k - r| * 2 = |((2 : ℤ) ^ k - r) * 2| by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]]
    exact abs_le.mpr ⟨h1, h2⟩
  have habs_R : |(((2 : ℤ) ^ k - r : ℤ) : ℝ)| ≤ (d : ℝ) / 2 := by
    have h1 : |(((2 : ℤ) ^ k - r : ℤ) : ℝ)| * 2 ≤ (d : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast habs_Z
    linarith only [h1]
  have hcast_d : ((2 : ℝ) ^ (k + 1)) = (d : ℝ) := by dsimp only [d]; push_cast; rfl
  rw [hcast_d, hdiff_R, abs_div, abs_of_pos hdR_pos, div_le_iff₀ hdR_pos]
  linarith only [habs_R]

theorem step1KleinParam_fields {Dj sTopSq : Nat}
    (hN_lo : 2 ^ 76 ≤ ((Dj * PI_136) / 2 ^ 384) / sTopSq)
    (hN_hi : ((Dj * PI_136) / 2 ^ 384) / sTopSq < 2 ^ 104) :
    let N := ((Dj * PI_136) / 2 ^ 384) / sTopSq
    let kp := step1KleinParam Dj sTopSq
    kp.invSig2 = N ∧
    kp.m_j = (103 - Nat.log2 N) / 2 ∧
    kp.cMaxFp.toNat = (LN2_SQ_128_CEIL * 2 ^ 38) / (N * 2 ^ (2 * kp.m_j)) + 3 := by
  intro N kp
  obtain ⟨hm_le, hc_lt, _⟩ := step1_kleinParam_sound hN_lo hN_hi
  have hmin : min 13 ((103 - Nat.log2 N) / 2) = (103 - Nat.log2 N) / 2 := Nat.min_eq_right hm_le
  have hN_hi64 : N / 2 ^ 64 < 2 ^ 64 := by
    have : N < 2 ^ 128 := lt_trans hN_hi (by decide)
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
    exact lt_of_lt_of_le this (by decide)
  refine ⟨?_, ?_, ?_⟩
  · unfold KleinCoordParam.invSig2; dsimp only [kp, step1KleinParam]
    rw [BitVec.toNat_ofNat, bv64_toNat_eq hN_hi64]
    change N % 2 ^ 64 + N / 2 ^ 64 * 2 ^ 64 = N
    rw [Nat.mul_comm]; exact Nat.mod_add_div N (2 ^ 64)
  · dsimp only [kp, step1KleinParam]; exact hmin
  · dsimp only [kp, step1KleinParam]; rw [hmin]
    exact bv64_toNat_eq hc_lt

theorem dBabaiMaxBit_eq_top_or_D (sTopSq : Nat) (D : Nat → Nat) (m : Nat) :
    dBabaiMaxBit sTopSq D m = Nat.log2 sTopSq + 353 ∨
      ∃ j < m, dBabaiMaxBit sTopSq D m = Nat.log2 (D j) := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    unfold dBabaiMaxBit
    rcases le_total (dBabaiMaxBit sTopSq D m) (Nat.log2 (D m)) with hle | hge
    · rw [max_eq_right hle]; exact Or.inr ⟨m, by omega, rfl⟩
    · rw [max_eq_left hge]
      rcases ih with h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, h⟩

-- =====================================================================
-- Section 2: `.abort` Validity (`step1Abort_valid`)
-- =====================================================================

/-- Proves the `.abort` clause of `Step1OutcomeValid` directly from `Step1AbortDet` + `hD_lo`. -/
theorem step1Abort_valid {p k m detSqFp32 pIdx : Nat} {psi : List Nat} {basis : Basis k}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ} {sf : State}
    (hpIdx : pIdx < 144)
    (hM : Step0MathData k m detSqFp32 basis B_act D_s0 η_s0)
    (hD_lo : ∀ i < m, (1 - η_s0) * gsSqR B_act i ≤ (D_s0 i : ℝ) / (2 : ℝ) ^ 384)
    (hAb : let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
      let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let sp := Nat.log2 e.val - 3
      Step1AbortDet regs.scratch.1 k m sp e.val detSqFp32 (certifiedTSq m 384 D_s0)
        (fullStep1BInit B_act m e.val psi) sf) :
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let psiZ : Fin m → ZMod e.val := fun j => (psi.getD j.val 0 : ZMod e.val)
    let B_norm : Matrix (Fin m) (Fin m) ℝ := normGS B_act hM.hmk
    ∃ y : Fin m → ℤ, y ≠ 0 ∧ primalSuperlatticeMem e.val (zOfPsi psiZ) y ∧
      vecSqNorm (((1 : ℝ) / (e.val : ℝ)) • B_norm.mulVec (liftZ y)) ≤ ((1251 : ℝ) / 10000) ^ 2 := by
  intro e psiZ B_norm
  set regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1
  set sp := Nat.log2 e.val - 3
  set B_init := fullStep1BInit B_act m e.val psi
  set B_LLL := stateToMat sb m B_init sf
  set det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
  have hm1 : 1 ≤ m := by have := hM.hm40; omega
  have hmk := hM.hmk; have hk1 := hM.hk1
  have hk0 : 0 < k := hk1
  obtain ⟨hp_pos, hsp_ge, hsp_le, hp_pow_lo, hp_pow_hi⟩ := prothPrime_pos_sp hpIdx
  obtain ⟨hB_init_det, hB_sup_pref, hB_sup_last, _⟩ := fullStep1BInit_spec hM.hB_det hm1 hmk hp_pos psi
  change (Matrix.of B_init).det ≠ 0 at hB_init_det
  change ∀ r (hr : r < m - 1), ∀ c : Fin k, B_init ⟨r, by omega⟩ c = (e.val : ℤ) * B_act ⟨r, by omega⟩ c at hB_sup_pref
  change ∀ c : Fin k, B_init ⟨m - 1, by omega⟩ c =
    B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), ((psi.getD j.val 0 : Nat) : ℤ) * B_act ⟨j.val, by omega⟩ c at hB_sup_last
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => gsSqR_pos hM.hB_det i) _
  have hdet2m_ge1 : 1 ≤ det2m := Real.one_le_rpow (prod_gsSqR_ge_one hM.hB_det hmk) (by positivity)
  have hp_posR : (0 : ℝ) < (e.val : ℝ) := by exact_mod_cast hp_pos
  have hscale_pos : 0 < (e.val : ℝ) ^ 2 * det2m := by positivity
  -- Helper extracting `(y, y ≠ 0, vecSqNorm = gsSqR B_LLL 0 / (p^2 * det2m))` from `U`
  have extract_y : ∀ (hdetL : (Matrix.of B_LLL).det ≠ 0) (hS : SameRowLat B_LLL B_init)
      (hfix : ∀ r (hr : r < k), m ≤ r → B_LLL ⟨r, hr⟩ = B_init ⟨r, hr⟩)
      (hpsi : PsiInv B_LLL B_init (fun r => getU sf (psiEntryAddr sb r) 4) (fun r => if r = m - 1 then 1 else 0) e.val m),
      ∃ (U : Matrix (Fin m) (Fin m) ℤ) (y : Fin m → ℤ),
        y = (superBasisMat m e.val psi).mulVec (fun u => U ⟨0, hm1⟩ u) ∧
        y ≠ 0 ∧
        (∀ i : Fin m, (y i : ZMod e.val) = ((U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ : ZMod e.val) * zOfPsi psiZ i)) ∧
        (getU sf (psiEntryAddr sb 0) 4 < e.val ∧
          ((getU sf (psiEntryAddr sb 0) 4 : ℤ) - U ⟨0, hm1⟩ ⟨m - 1, by omega⟩) % (e.val : ℤ) = 0) ∧
        vecSqNorm (((1 : ℝ) / (e.val : ℝ)) • B_norm.mulVec (liftZ y)) = gsSqR B_LLL 0 / ((e.val : ℝ) ^ 2 * det2m) ∧
        (∀ c : Fin k, B_LLL ⟨0, hk1⟩ c = ∑ j : Fin m, y j * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c) := by
    intro hdetL hS hfix hpsi
    obtain ⟨U, hUdet, hUB, hUpsi⟩ := psiInv_exists_unimodular hdetL hB_init_det hS hfix hpsi
    let y : Fin m → ℤ := (superBasisMat m e.val psi).mulVec (fun u => U ⟨0, hm1⟩ u)
    have hrow0_nz : (fun u => U ⟨0, hm1⟩ u) ≠ 0 := by
      intro hz
      have hdet0 : U.det = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨0, hm1⟩ (fun u => congrFun hz u)
      rw [hdet0, abs_zero] at hUdet; norm_num at hUdet
    have hy_nz : y ≠ 0 := fun hy0 => hrow0_nz (superBasisMat_mulVec_injective hm1 hp_pos psi (by
      rw [Matrix.mulVec_zero]; exact hy0))
    have hy_mod : ∀ i : Fin m, (y i : ZMod e.val) = (U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ : ZMod e.val) * zOfPsi psiZ i := by
      obtain ⟨c, hc⟩ := superBasisMat_mulVec_mem_span hm1 psi (fun u => U ⟨0, hm1⟩ u)
      have hc_eq : c = (U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ : ZMod e.val) := by
        have h := congrFun hc ⟨m - 1, by omega⟩
        simp only [Pi.smul_apply, smul_eq_mul] at h
        unfold zOfPsi at h; rw [ite_eq_left (by omega : m - 1 + 1 = m), mul_one] at h
        have hy_last : y ⟨m - 1, by omega⟩ = U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ := by
          dsimp only [y]
          rw [superBasisMat_mulVec_apply hm1]
          have hnot : ¬((⟨m - 1, by omega⟩ : Fin m).val + 1 < m) := by dsimp only; omega
          rw [ite_eq_right hnot]
        change (y ⟨m - 1, by omega⟩ : ZMod e.val) = c at h
        rw [hy_last] at h; exact h.symm
      intro i
      have h := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, hc_eq] at h
      exact h
    have hpsi0_rel : getU sf (psiEntryAddr sb 0) 4 < e.val ∧
        ((getU sf (psiEntryAddr sb 0) 4 : ℤ) - U ⟨0, hm1⟩ ⟨m - 1, by omega⟩) % (e.val : ℤ) = 0 := by
      obtain ⟨hlt, hmod⟩ := hUpsi ⟨0, hm1⟩
      have hsum : ∑ u : Fin m, U ⟨0, hm1⟩ u * ((if u.val = m - 1 then 1 else 0 : Nat) : ℤ) =
          U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · rw [ite_eq_left rfl]; push_cast; ring
        · intro u _ hne
          have hne' : u.val ≠ m - 1 := fun h => hne (Fin.ext h)
          rw [ite_eq_right hne']; push_cast; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hmod; exact ⟨hlt, hmod⟩
    let w0 : Fin m → ℤ := Pi.single ⟨0, hm1⟩ 1
    have hBsup_y : (((1 : ℝ) / (e.val : ℝ)) • (B_norm * ((superBasisMat m e.val psi * Uᵀ).map Int.cast))).mulVec (liftZ w0) =
        ((1 : ℝ) / (e.val : ℝ)) • B_norm.mulVec (liftZ y) := by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      congr 2; ext j
      have h1 : (superBasisMat m e.val psi * Uᵀ).mulVec w0 = y := by
        rw [← Matrix.mulVec_mulVec]; congr 1; ext u
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, w0]
        rw [Finset.sum_eq_single ⟨0, hm1⟩]
        · simp only [Pi.single_eq_same, mul_one]
        · intro r _ hne; simp only [Pi.single_eq_of_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcast : ((superBasisMat m e.val psi * Uᵀ).map Int.cast).mulVec (liftZ w0) j =
          ((superBasisMat m e.val psi * Uᵀ).mulVec w0 j : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, liftZ]; push_cast; rfl
      rw [hcast, h1]; rfl
    have hgs_w0 : gsNorm (fun i => Real.sqrt (gsSqR B_LLL i.val / ((e.val : ℝ) ^ 2 * det2m)))
        (fun i j => (gsMuQ B_LLL i.val j.val (Nat.lt_of_lt_of_le i.isLt hmk) (Nat.lt_of_lt_of_le j.isLt hmk) : ℝ)) w0 ^ 2 =
        gsSqR B_LLL 0 / ((e.val : ℝ) ^ 2 * det2m) := by
      rw [sq_gsNorm, Finset.sum_eq_single ⟨0, hm1⟩]
      · unfold gsCoord
        have hflt : ∑ j ∈ Finset.univ.filter (fun j : Fin m => (⟨0, hm1⟩ : Fin m) < j),
            (gsMuQ B_LLL j.val 0 (Nat.lt_of_lt_of_le j.isLt hmk) hk1 : ℝ) * (w0 j : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hne : j ≠ ⟨0, hm1⟩ := (Finset.mem_filter.mp hj).2.ne'
            simp only [w0, Pi.single_eq_of_ne hne, Int.cast_zero, mul_zero]
        rw [hflt, add_zero, show w0 ⟨0, hm1⟩ = 1 from Pi.single_eq_same _ _, Int.cast_one, mul_one,
            Real.sq_sqrt (div_nonneg (gsSqR_pos hdetL 0).le hscale_pos.le)]
      · intro i _ hne
        unfold gsCoord
        have hwi : w0 i = 0 := by simp only [w0, Pi.single_eq_of_ne hne]
        have hflt : ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            (gsMuQ B_LLL j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) : ℝ) * (w0 j : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hgt : 0 < j.val := by have := Fin.lt_def.mp (Finset.mem_filter.mp hj).2; omega
            have hjne : j ≠ ⟨0, hm1⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp only [w0, Pi.single_eq_of_ne hjne, Int.cast_zero, mul_zero]
        rw [hwi, Int.cast_zero, hflt, add_zero, mul_zero, sq, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnorm_y : vecSqNorm (((1 : ℝ) / (e.val : ℝ)) • B_norm.mulVec (liftZ y)) =
        gsSqR B_LLL 0 / ((e.val : ℝ) ^ 2 * det2m) := by
      have hgs := gsNorm_sq_eq_vecSqNorm_Bsup hm1 hmk hp_pos hM.hB_det hdetL hB_sup_pref hB_sup_last hUB w0
      dsimp only at hgs
      rw [← hBsup_y, ← hgs, hgs_w0]
    have hB0_eq : ∀ c : Fin k, B_LLL ⟨0, hk1⟩ c = ∑ j : Fin m, y j * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c := fun c => by
      have hinit_mat : ∀ u : Fin m,
          B_init ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmk⟩ c =
            ∑ j : Fin m, superBasisMat m e.val psi j u * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c := fun u => by
        by_cases hu : u.val + 1 < m
        · rw [hB_sup_pref u.val (by omega) c, Finset.sum_eq_single u]
          · dsimp only [superBasisMat]; rw [ite_eq_left hu, ite_eq_left rfl]
          · intro j _ hne; dsimp only [superBasisMat]; rw [ite_eq_left hu, ite_eq_right hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hueq : u.val = m - 1 := by have := u.isLt; omega
          have huf : u = ⟨m - 1, by omega⟩ := Fin.ext hueq
          rw [huf, hB_sup_last c, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
          have hlast_t : superBasisMat m e.val psi ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ = 1 := by
            dsimp only [superBasisMat]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hlast_t, one_mul]; congr 1
          refine Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin m))
            (fun j _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin m => x.val) h))
            (fun j hj => ⟨⟨j.val, by have := (Finset.mem_erase.mp hj).1; have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun j _ => by dsimp only [superBasisMat]; rw [ite_eq_right (by omega), ite_eq_left (by omega)])
      rw [hUB ⟨0, hm1⟩ c]
      calc ∑ u : Fin m, U ⟨0, hm1⟩ u * B_init ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmk⟩ c
          = ∑ u : Fin m, ∑ j : Fin m, (superBasisMat m e.val psi j u * U ⟨0, hm1⟩ u) *
              B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c :=
            Finset.sum_congr rfl fun u _ => by rw [hinit_mat u, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin m, y j * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_mul]; rfl
    exact ⟨U, y, rfl, hy_nz, hy_mod, hpsi0_rel, hnorm_y, hB0_eq⟩
  -- Dispatch the 2 abort branches
  rcases hAb with ⟨hdetL, hS, hfix, hpsi, ⟨_, hgs_lt⟩, _⟩ |
      ⟨hdetL, hS, hfix, hpsi, _, hD0_err, hD0_le, hnohit, _⟩
  · -- Branch 1: Early exit `gsSqQ B_LLL 0 < 2^(2*sp) ≤ p^2 / 64`
    obtain ⟨U, y, _, hy_nz, hy_mod, _, hnorm_y, hB0_eq⟩ := extract_y hdetL hS hfix hpsi
    have hgs_ltR : gsSqR B_LLL 0 < (e.val : ℝ) ^ 2 / 64 := by
      have h1 : gsSqR B_LLL 0 < (2 : ℝ) ^ (2 * sp) := by
        unfold gsSqR; rw [dite_eq_left hk0]; exact_mod_cast hgs_lt
      have h2 : (64 : ℝ) * (2 : ℝ) ^ (2 * sp) ≤ (e.val : ℝ) ^ 2 := by
        have hnat : 64 * 2 ^ (2 * sp) ≤ e.val ^ 2 := by
          have hpow : 64 * 2 ^ (2 * sp) = (2 ^ (sp + 3)) ^ 2 := by
            rw [Nat.pow_add, mul_pow, show (2 ^ 3) ^ 2 = 64 by decide, ← pow_mul, mul_comm 2 sp]; ring
          rw [hpow]; exact Nat.pow_le_pow_left hp_pow_lo 2
        exact_mod_cast hnat
      linarith only [h1, h2]
    have hcoeff_nz : (U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ : ZMod e.val) ≠ 0 := by
      intro h0
      have hdvd_y : ∀ i : Fin m, (e.val : ℤ) ∣ y i := fun i => by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hy_mod i, h0, zero_mul]
      let y' : Fin m → ℤ := fun i => y i / (e.val : ℤ)
      have hy_eq : ∀ i : Fin m, y i = (e.val : ℤ) * y' i := fun i => by
        obtain ⟨q, hq⟩ := hdvd_y i
        dsimp only [y']; rw [hq, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp_pos.ne')]
      have hy'_nz : y' ≠ 0 := fun hz => hy_nz (funext fun i => by
        simp only [hy_eq i, congrFun hz i, Pi.zero_apply, mul_zero])
      have hv_nz : ∃ c : Fin k, ∑ j : Fin m, y' j * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c ≠ 0 := by
        by_contra hall; push_neg at hall
        let zFull : Fin k → ℤ := fun j => if hj : j.val < m then y' ⟨j.val, hj⟩ else 0
        have hmul0 : (Matrix.of B_act)ᵀ.mulVec zFull = 0 := funext fun c => by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply]
          have hsub : ∑ j : Fin k, B_act j c * zFull j =
              ∑ j : Fin m, y' j * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c := by
            let g : Fin m → Fin k := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩
            have h1 : ∑ x ∈ Finset.univ.image g, B_act x c * zFull x = ∑ j : Fin k, B_act j c * zFull j :=
              Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
                simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
                have hnm : ¬x.val < m := fun hlt => hx ⟨x.val, hlt⟩ (Fin.ext rfl)
                dsimp only [zFull]; rw [dite_eq_right hnm, mul_zero]
            rw [← h1, Finset.sum_image (f := fun x : Fin k => B_act x c * zFull x) (g := g)
              (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))]
            refine Finset.sum_congr rfl fun j _ => by
              dsimp only [g, zFull]; rw [dite_eq_left j.isLt, mul_comm]
          rw [hsub]; exact hall c
        have hz_eq0 : zFull = 0 := by
          have hdetT : (Matrix.of B_act)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hM.hB_det
          have hmulQ : ((Matrix.of B_act)ᵀ.map (Int.castRingHom ℚ)).mulVec (fun j => (zFull j : ℚ)) = 0 := funext fun c => by
            have := congrArg (Int.cast (R := ℚ)) (congrFun hmul0 c)
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this ⊢
            push_cast at this ⊢; exact this
          have hdetQ : ((Matrix.of B_act)ᵀ.map (Int.castRingHom ℚ)).det ≠ 0 := by
            change ((Int.castRingHom ℚ).mapMatrix (Matrix.of B_act)ᵀ).det ≠ 0
            rw [← RingHom.map_det]
            exact Int.cast_ne_zero.mpr hdetT
          have hu : IsUnit ((Matrix.of B_act)ᵀ.map (Int.castRingHom ℚ)) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetQ)
          obtain ⟨Q, hQ⟩ := hu.exists_left_inv
          have hzq : (fun j => (zFull j : ℚ)) = 0 := by
            calc (fun j => (zFull j : ℚ)) = (1 : Matrix (Fin k) (Fin k) ℚ).mulVec _ := (Matrix.one_mulVec _).symm
              _ = Q.mulVec (((Matrix.of B_act)ᵀ.map (Int.castRingHom ℚ)).mulVec _) := by rw [← hQ, Matrix.mulVec_mulVec]
              _ = 0 := by rw [hmulQ, Matrix.mulVec_zero]
          exact funext fun j => Int.cast_eq_zero.mp (congrFun hzq j)
        apply hy'_nz; funext j
        have := congrFun hz_eq0 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩
        dsimp only [zFull, Pi.zero_apply] at this; rw [dite_eq_left j.isLt] at this; exact this
      obtain ⟨c0, hc0⟩ := hv_nz
      have hsq_ge1 : (1 : ℝ) ≤ ∑ c : Fin k, (∑ j : Fin m, (y' j : ℝ) * (B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℝ)) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (∑ j : Fin m, (y' j : ℝ) * (B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c0 : ℝ)) ^ 2 := by
          have hcast : (∑ j : Fin m, (y' j : ℝ) * (B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c0 : ℝ)) =
              ((∑ j : Fin m, y' j * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c0 : ℤ) : ℝ) := by push_cast; rfl
          rw [hcast]
          have hge1 : (1 : ℤ) ≤ (∑ j : Fin m, y' j * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c0) ^ 2 := by
            nlinarith [sq_pos_of_ne_zero hc0]
          exact_mod_cast hge1
        exact h1.trans (Finset.single_le_sum
          (f := fun c : Fin k => (∑ j : Fin m, (y' j : ℝ) * (B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℝ)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ c0))
      have hB0_sq : gsSqR B_LLL 0 = (e.val : ℝ) ^ 2 *
          ∑ c : Fin k, (∑ j : Fin m, (y' j : ℝ) * (B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℝ)) ^ 2 := by
        let w0 : Fin m → ℤ := Pi.single ⟨0, hm1⟩ 1
        have hgs0 := gsNorm_sq_eq_rowComb_sq hdetL hmk w0
        dsimp only at hgs0
        have hlhs : gsNorm (fun i => Real.sqrt (gsSqR B_LLL i.val))
            (fun i j => (gsMuQ B_LLL i.val j.val (Nat.lt_of_lt_of_le i.isLt hmk) (Nat.lt_of_lt_of_le j.isLt hmk) : ℝ))
            w0 ^ 2 = gsSqR B_LLL 0 := by
          rw [sq_gsNorm, Finset.sum_eq_single ⟨0, hm1⟩]
          · unfold gsCoord
            have hflt : ∑ j ∈ Finset.univ.filter (fun j : Fin m => (⟨0, hm1⟩ : Fin m) < j),
                (gsMuQ B_LLL j.val 0 (Nat.lt_of_lt_of_le j.isLt hmk) hk1 : ℝ) * (w0 j : ℝ) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hne : j ≠ ⟨0, hm1⟩ := (Finset.mem_filter.mp hj).2.ne'
                simp only [w0, Pi.single_eq_of_ne hne, Int.cast_zero, mul_zero]
            rw [hflt, add_zero, show w0 ⟨0, hm1⟩ = 1 from Pi.single_eq_same _ _, Int.cast_one, mul_one,
                Real.sq_sqrt (gsSqR_pos hdetL 0).le]
          · intro i _ hne; unfold gsCoord
            have hwi : w0 i = 0 := by simp only [w0, Pi.single_eq_of_ne hne]
            have hflt : ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
                (gsMuQ B_LLL j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) : ℝ) * (w0 j : ℝ) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hgt : 0 < j.val := by have := Fin.lt_def.mp (Finset.mem_filter.mp hj).2; omega
                have hjne : j ≠ ⟨0, hm1⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                simp only [w0, Pi.single_eq_of_ne hjne, Int.cast_zero, mul_zero]
            rw [hwi, Int.cast_zero, hflt, add_zero, mul_zero, sq, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hlhs, hgs0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h1 : ∑ j : Fin m, (w0 j : ℝ) * (B_LLL ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℝ) =
            (B_LLL ⟨0, hk1⟩ c : ℝ) := by
          rw [Finset.sum_eq_single ⟨0, hm1⟩]
          · rw [show w0 ⟨0, hm1⟩ = 1 from Pi.single_eq_same _ _, Int.cast_one, one_mul]
          · intro j _ hne
            simp only [w0, Pi.single_eq_of_ne hne, Int.cast_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, hB0_eq c]
        have h2 : ((∑ j : Fin m, y j * B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℤ) : ℝ) =
            (e.val : ℝ) * ∑ j : Fin m, (y' j : ℝ) * (B_act ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c : ℝ) := by
          push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [hy_eq j]; push_cast; ring
        rw [h2, mul_pow]
      have hge : (e.val : ℝ) ^ 2 ≤ gsSqR B_LLL 0 := by
        rw [hB0_sq]; exact le_mul_of_one_le_right (sq_nonneg _) hsq_ge1
      linarith only [hge, hgs_ltR, sq_pos_of_pos hp_posR]
    refine ⟨y, hy_nz, ⟨(U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ : ZMod e.val), hcoeff_nz, funext hy_mod⟩, ?_⟩
    rw [hnorm_y, div_le_iff₀ hscale_pos]
    have h1 : (e.val : ℝ) ^ 2 / 64 ≤ ((1251 : ℝ) / 10000) ^ 2 * ((e.val : ℝ) ^ 2 * det2m) := by
      have hc : (1 : ℝ) / 64 ≤ ((1251 : ℝ) / 10000) ^ 2 := by norm_num
      calc (e.val : ℝ) ^ 2 / 64 = (1 / 64 : ℝ) * (e.val : ℝ) ^ 2 := by ring
        _ ≤ ((1251 : ℝ) / 10000) ^ 2 * (e.val : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ ≤ ((1251 : ℝ) / 10000) ^ 2 * ((e.val : ℝ) ^ 2 * det2m) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hdet2m_ge1) (sq_nonneg _)
    exact hgs_ltR.le.trans h1
  · -- Branch 2: `r_min` abort (`D[0] ≤ thresh` and `¬hit`)
    obtain ⟨U, y, _, hy_nz, hy_mod, hpsi0_rel, hnorm_y, hB0_eq⟩ := extract_y hdetL hS hfix hpsi
    have hgs_bound : gsSqR B_LLL 0 / ((e.val : ℝ) ^ 2 * det2m) ≤ ((1251 : ℝ) / 10000) ^ 2 := by
      have h2sp : (0 : ℝ) < (2 : ℝ) ^ (2 * sp) := by positivity
      have h2384 : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
      have hD0_lo : (1 - (1 : ℝ) / (2 : ℝ) ^ 384) * (gsSqR B_LLL 0 / (2 : ℝ) ^ (2 * sp)) ≤
          (getU sf (dEntryAddr sb 0) 14 : ℝ) / (2 : ℝ) ^ 384 := by
        have := (abs_le.mp hD0_err).1; linarith only [this]
      have hD0_hi : (getU sf (dEntryAddr sb 0) 14 : ℝ) / (2 : ℝ) ^ 384 ≤
          ((e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ)) / (2 : ℝ) ^ (2 * sp + 38) := by
        have hnat : getU sf (dEntryAddr sb 0) 14 * 2 ^ (2 * sp + 38) ≤ e.val * e.val * (detSqFp32 + 1) * 2 ^ 384 :=
          (Nat.mul_le_mul_right _ hD0_le).trans (Nat.div_mul_le_self _ _)
        have hR : (getU sf (dEntryAddr sb 0) 14 : ℝ) * (2 : ℝ) ^ (2 * sp + 38) ≤
            (e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) * (2 : ℝ) ^ 384 := by
          have : ((getU sf (dEntryAddr sb 0) 14 * 2 ^ (2 * sp + 38) : Nat) : ℝ) ≤
              ((e.val * e.val * (detSqFp32 + 1) * 2 ^ 384 : Nat) : ℝ) := by exact_mod_cast hnat
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq] using this
        rw [div_le_div_iff₀ h2384 (by positivity)]; exact hR
      have hcomb := hD0_lo.trans hD0_hi
      have hpow38 : (2 : ℝ) ^ (2 * sp + 38) = (2 : ℝ) ^ (2 * sp) * (64 * (2 : ℝ) ^ 32) := by
        rw [pow_add, show (2 : ℝ) ^ 38 = 64 * (2 : ℝ) ^ 32 by rw [show (38 : Nat) = 6 + 32 by decide, pow_add]; norm_num]
      rw [hpow38] at hcomb
      have hmul : (1 - (1 : ℝ) / (2 : ℝ) ^ 384) * gsSqR B_LLL 0 ≤
          ((e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ)) / (64 * (2 : ℝ) ^ 32) := by
        have h := mul_le_mul_of_nonneg_right hcomb h2sp.le
        have hl : (1 - (1 : ℝ) / (2 : ℝ) ^ 384) * (gsSqR B_LLL 0 / (2 : ℝ) ^ (2 * sp)) * (2 : ℝ) ^ (2 * sp) =
            (1 - (1 : ℝ) / (2 : ℝ) ^ 384) * gsSqR B_LLL 0 := by field_simp [h2sp.ne']
        have hr : (e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) / ((2 : ℝ) ^ (2 * sp) * (64 * (2 : ℝ) ^ 32)) * (2 : ℝ) ^ (2 * sp) =
            (e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) / (64 * (2 : ℝ) ^ 32) := by field_simp [h2sp.ne']
        rwa [hl, hr] at h
      have hdet1 : ((detSqFp32 + 1 : Nat) : ℝ) / (64 * (2 : ℝ) ^ 32) ≤ (10002 / 640000 : ℝ) * det2m := by
        have h1 : ((detSqFp32 + 1 : Nat) : ℝ) ≤ (10002 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32 := by
          push_cast
          have h2 : (1 : ℝ) ≤ (1 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32 := by
            have h32 : (10000 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
            nlinarith only [hdet2m_ge1, h32]
          linarith only [hM.hdet_ub, h2]
        rw [div_le_iff₀ (by positivity)]; linarith only [h1]
      have hrh : ((e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ)) / (64 * (2 : ℝ) ^ 32) ≤
          (10002 / 640000 : ℝ) * ((e.val : ℝ) ^ 2 * det2m) := by
        rw [mul_div_assoc]
        have h1 := mul_le_mul_of_nonneg_left hdet1 (sq_nonneg (e.val : ℝ))
        linarith only [h1]
      have h384 : (10002 / 640000 : ℝ) ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ 384) * ((1251 : ℝ) / 10000) ^ 2 := by
        have h2s : (1 : ℝ) / (2 : ℝ) ^ 384 ≤ 1 / 10000 := by
          rw [one_div_le_one_div (by positivity) (by norm_num)]
          exact le_trans (by norm_num : (10000 : ℝ) ≤ (2 : ℝ) ^ 14) (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 384))
        nlinarith only [h2s]
      rw [div_le_iff₀ hscale_pos]
      have hpos_f : (0 : ℝ) < 1 - (1 : ℝ) / (2 : ℝ) ^ 384 := by
        have hlt : (1 : ℝ) / (2 : ℝ) ^ 384 < 1 / 2 := by
          rw [one_div_lt_one_div (by positivity) (by norm_num)]
          exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < (2 : ℝ) ^ 2)
            (pow_le_pow_right₀ (by norm_num) (by decide : 2 ≤ 384))
        linarith only [hlt]
      nlinarith only [hmul.trans hrh, h384, hpos_f, hscale_pos]
    have hcoeff_nz : (U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ : ZMod e.val) ≠ 0 := by
      intro h0
      have hdvd_U : (e.val : ℤ) ∣ U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hpsi0_z : getU sf (psiEntryAddr sb 0) 4 = 0 := by
        have hdvd_sub : (e.val : ℤ) ∣ (getU sf (psiEntryAddr sb 0) 4 : ℤ) - U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ :=
          Int.dvd_of_emod_eq_zero hpsi0_rel.2
        have hdvd_p : (e.val : ℤ) ∣ (getU sf (psiEntryAddr sb 0) 4 : ℤ) := by
          have := dvd_add hdvd_sub hdvd_U; rwa [sub_add_cancel] at this
        obtain ⟨q, hq⟩ := hdvd_p
        have hlt := hpsi0_rel.1
        have hq0 : q = 0 := by nlinarith
        subst hq0; omega
      have hdvd_y : ∀ i : Fin m, (e.val : ℤ) ∣ y i := fun i => by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hy_mod i, h0, zero_mul]
      have hdvd_B0 : ∀ c : Fin k, (e.val : ℤ) ∣ B_LLL ⟨0, hk1⟩ c := fun c => by
        rw [hB0_eq c]; exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hdvd_y j) _
      have hsum_eq : ((∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (e.val : ℤ)) *
          (getS sf (bEntryAddr sb k 0 c) 4 / (e.val : ℤ))).toNat : Nat) : ℝ) = gsSqR B_LLL 0 / (e.val : ℝ) ^ 2 := by
        have hgs0 : gsSqR B_LLL 0 = ∑ c : Fin k, (B_LLL ⟨0, hk1⟩ c : ℝ) ^ 2 := by
          unfold gsSqR; rw [dite_eq_left hk0, ← gsR_self B_LLL hdetL hk0, gsR_eq_cholesky B_LLL hk0 hk0]
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, gramMat, Matrix.of_apply]
          push_cast; refine Finset.sum_congr rfl fun c _ => by ring
        rw [hgs0, Finset.sum_div, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hb_eq : getS sf (bEntryAddr sb k 0 c.val) 4 = B_LLL ⟨0, hk1⟩ c := by
          dsimp only [B_LLL, stateToMat]; rw [ite_eq_left (by omega : 0 < m)]
        rw [hb_eq]
        obtain ⟨q, hq⟩ := hdvd_B0 c
        have hdiv : B_LLL ⟨0, hk1⟩ c / (e.val : ℤ) = q := by
          rw [hq, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp_pos.ne')]
        rw [hdiv, show ((q * q).toNat : ℝ) = (q : ℝ) ^ 2 by
          have hnn : 0 ≤ q * q := mul_self_nonneg q
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring, hq]
        push_cast; field_simp [hp_posR.ne']
      have ⟨_, hT_ge⟩ := certifiedTSq_ge hm1 hM.hη_0 hM.hη_1 (fun i _ => gsSqR_pos hM.hB_det i)
        (prod_gsSqR_ge_one hM.hB_det hmk) hM.hD_pos hD_lo
      have hlt_T : (gsSqR B_LLL 0 / (e.val : ℝ) ^ 2) < (certifiedTSq m 384 D_s0 : ℝ) := by
        have h1 : gsSqR B_LLL 0 / (e.val : ℝ) ^ 2 ≤ ((1251 : ℝ) / 10000) ^ 2 * det2m := by
          rw [div_le_iff₀ (sq_pos_of_pos hp_posR)]
          have := (div_le_iff₀ hscale_pos).mp hgs_bound
          linarith only [this]
        have h2 : ((1251 : ℝ) / 10000) ^ 2 * det2m <
            (9999999 / 10000000 : ℝ) * ((Submission.Step0.GAMMA_NUM : ℝ) / (Submission.Step0.GAMMA_DEN : ℝ)) ^ 2 * det2m - 1 := by
          have hg : (8 : ℝ) ≤ (9999999 / 10000000 : ℝ) * ((Submission.Step0.GAMMA_NUM : ℝ) / (Submission.Step0.GAMMA_DEN : ℝ)) ^ 2 := by
            unfold Submission.Step0.GAMMA_NUM Submission.Step0.GAMMA_DEN; norm_num
          have h1251 : ((1251 : ℝ) / 10000) ^ 2 ≤ 1 := by norm_num
          nlinarith only [hg, h1251, hdet2m_ge1]
        exact (h1.trans_lt h2).trans hT_ge
      have hle_T : (∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (e.val : ℤ)) *
          (getS sf (bEntryAddr sb k 0 c) 4 / (e.val : ℤ))).toNat) ≤ certifiedTSq m 384 D_s0 := by
        have hR : ((∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (e.val : ℤ)) *
            (getS sf (bEntryAddr sb k 0 c) 4 / (e.val : ℤ))).toNat : Nat) : ℝ) < (certifiedTSq m 384 D_s0 : ℝ) := by
          rw [hsum_eq]; exact hlt_T
        exact Nat.le_of_lt (by exact_mod_cast hR)
      rcases hnohit with hnz | hgt
      · exact hnz hpsi0_z
      · exact Nat.not_le_of_gt hgt hle_T
    refine ⟨y, hy_nz, ⟨(U ⟨0, hm1⟩ ⟨m - 1, by omega⟩ : ZMod e.val), hcoeff_nz, funext hy_mod⟩, ?_⟩
    rw [hnorm_y]; exact hgs_bound

-- =====================================================================
-- Section 3: `.ready` Klein Parameter Validity (`step1Ready_klein_valid`)
-- =====================================================================

/-- Builds `KleinNDParamValid m M_k P_k` and proves the `s0_real` bracket + `531/100 ≤ (s_top / r j)^2`. -/
theorem step1Ready_klein_valid {p k m detSqFp32 pIdx s0Fp32 : Nat} {psi : List Nat} {basis : Basis k}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ} {sf : State}
    (hpIdx : pIdx < 144)
    (hM : Step0MathData k m detSqFp32 basis B_act D_s0 η_s0)
    (hs0Light : (dimParams m).s0LightFp32 ≤ s0Fp32)
    (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hRd : let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
      let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      Step1ReadyDet regs.scratch.1 k m sp e.val detSqFp32 sTopSq (certifiedTSq m 384 D_s0)
        B_act (fullStep1BInit B_act m e.val psi) sf) :
    let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let sp := Nat.log2 e.val - 3
    let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
    let B_init := fullStep1BInit B_act m e.val psi
    let B_LLL := stateToMat sb m B_init sf
    let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
    let M_k : Nat → Nat → Int := fun i j => (-(getS sf (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258
    let P_k : Nat → KleinCoordParam := fun j => step1KleinParam (getU sf (dEntryAddr sb j) 14) sTopSq
    ∃ hKlein : KleinNDParamValid m M_k P_k,
      hKlein.s_top = Real.sqrt ((sTopSq : ℝ) * (2 : ℝ) ^ (2 * sp) / ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m)) ∧
      hKlein.r = (fun j => Real.sqrt (gsSqR B_LLL j.val / ((e.val : ℝ) ^ 2 * det2m))) ∧
      hKlein.mu = (fun i j => (gsMuQ B_LLL i.val j.val (Nat.lt_of_lt_of_le i.isLt hM.hmk) (Nat.lt_of_lt_of_le j.isLt hM.hmk) : ℝ)) ∧
      (Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ≤ hKlein.s_top / (8 * Real.sqrt 2) ∧
        hKlein.s_top / (8 * Real.sqrt 2) ≤ Real.sqrt (1001 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32)) ∧
      (∀ j : Fin m, (531 / 100 : ℝ) ≤ (hKlein.s_top / hKlein.r j) ^ 2) := by
  intro regs sb e sp sTopSq B_init B_LLL det2m M_k P_k
  obtain ⟨hdetL, _, _, _, _, hub_eq, hD_eq, hmu_all, hN_bd, _, _, _, _, _, _⟩ := hRd
  have hm40 := hM.hm40; have hmk := hM.hmk; have hk65 := hM.hk65
  have hm65 : m ≤ 65 := by omega
  obtain ⟨hp_pos, hsp_ge, hsp_le, hp_pow_lo, hp_pow_hi⟩ := prothPrime_pos_sp hpIdx
  have hs0Lo : 2 ^ 32 ≤ s0Fp32 := le_trans (s0Light_ge_2pow32 hm40 hm65) hs0Light
  have hs0Hi33 : s0Fp32 < 2 ^ 33 := by split_ifs at hs0Hi <;> omega
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => gsSqR_pos hM.hB_det i) _
  have hp_posR : (0 : ℝ) < (e.val : ℝ) := by exact_mod_cast hp_pos
  have hscale_pos : 0 < (e.val : ℝ) ^ 2 * det2m := by positivity
  have hsTop_rel := computeSTopSqModel_rel_bounds hp_pow_lo hp_pow_hi hs0Lo hs0Hi33 hM.hdet_lo hdet2m_pos hM.hdet_lb hM.hdet_ub
  have hsTop_pos : (0 : ℝ) < (sTopSq : ℝ) := lt_of_lt_of_le (by
    have hs_pos : (0 : ℝ) < (s0Fp32 : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2 ^ 32) hs0Lo
    positivity) hsTop_rel.1
  let s_top : ℝ := Real.sqrt ((sTopSq : ℝ) * (2 : ℝ) ^ (2 * sp) / ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m))
  let r : Fin m → ℝ := fun j => Real.sqrt (gsSqR B_LLL j.val / ((e.val : ℝ) ^ 2 * det2m))
  let mu : Fin m → Fin m → ℝ := fun i j =>
    (gsMuQ B_LLL i.val j.val (Nat.lt_of_lt_of_le i.isLt hmk) (Nat.lt_of_lt_of_le j.isLt hmk) : ℝ)
  let σ_eff : Fin m → ℝ := fun j =>
    Real.sqrt (Real.pi * (2 : ℝ) ^ 104 / (((P_k j.val).invSig2 : Nat) : ℝ))
  have hs_top_pos : 0 < s_top := Real.sqrt_pos.mpr (by positivity)
  have hs_top_sq : s_top ^ 2 = (sTopSq : ℝ) * (2 : ℝ) ^ (2 * sp) / ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m) :=
    Real.sq_sqrt (by positivity)
  have hr_pos : ∀ j : Fin m, 0 < r j := fun j =>
    Real.sqrt_pos.mpr (div_pos (gsSqR_pos hdetL j.val) hscale_pos)
  have hr_sq : ∀ j : Fin m, (r j) ^ 2 = gsSqR B_LLL j.val / ((e.val : ℝ) ^ 2 * det2m) := fun j =>
    Real.sq_sqrt (div_nonneg (gsSqR_pos hdetL j.val).le hscale_pos.le)
  -- `s0_real = s_top / (8 * √2)` bounds from `computeSTopSqModel_rel_bounds`
  have hpow_alg : 128 * ((e.val : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32 * (2 : ℝ) ^ (2 * sp) =
      ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m * (8 ^ 2 * 2)) := by
    rw [div_pow, ← pow_mul, mul_comm sp 2]; field_simp [(by positivity : (2 : ℝ) ^ (2 * sp) ≠ 0)]; ring
  have hs0_sq_lo : (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 ≤ (s_top / (8 * Real.sqrt 2)) ^ 2 := by
    conv_rhs => rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs_top_sq, div_div]
    have hden : (0 : ℝ) < (2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m * (8 ^ 2 * 2) := by positivity
    rw [le_div_iff₀ hden]
    have h2 : (999 / 1000 : ℝ) * (128 * ((e.val : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32) * (2 : ℝ) ^ (2 * sp) ≤
        (sTopSq : ℝ) * (2 : ℝ) ^ (2 * sp) :=
      mul_le_mul_of_nonneg_right hsTop_rel.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * sp))
    have h3 : (999 / 1000 : ℝ) * (128 * ((e.val : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32) * (2 : ℝ) ^ (2 * sp) =
        (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m * (8 ^ 2 * 2)) := by
      calc _ = (999 / 1000 : ℝ) * (128 * ((e.val : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32 * (2 : ℝ) ^ (2 * sp)) := by ring
        _ = (999 / 1000 : ℝ) * (((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m * (8 ^ 2 * 2))) := by rw [hpow_alg]
        _ = _ := by ring
    linarith only [h2, h3]
  have hs0_sq_hi : (s_top / (8 * Real.sqrt 2)) ^ 2 ≤ (1001 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 := by
    conv_lhs => rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs_top_sq, div_div]
    have hden : (0 : ℝ) < (2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m * (8 ^ 2 * 2) := by positivity
    rw [div_le_iff₀ hden]
    have h2 : (sTopSq : ℝ) * (2 : ℝ) ^ (2 * sp) ≤
        (1001 / 1000 : ℝ) * (128 * ((e.val : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32) * (2 : ℝ) ^ (2 * sp) :=
      mul_le_mul_of_nonneg_right hsTop_rel.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * sp))
    have h3 : (1001 / 1000 : ℝ) * (128 * ((e.val : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32) * (2 : ℝ) ^ (2 * sp) =
        (1001 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m * (8 ^ 2 * 2)) := by
      calc _ = (1001 / 1000 : ℝ) * (128 * ((e.val : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32 * (2 : ℝ) ^ (2 * sp)) := by ring
        _ = (1001 / 1000 : ℝ) * (((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m * (8 ^ 2 * 2))) := by rw [hpow_alg]
        _ = _ := by ring
    linarith only [h2, h3]
  have hs0_lo : Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ≤ s_top / (8 * Real.sqrt 2) := by
    have hsq : (Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32)) ^ 2 ≤ (s_top / (8 * Real.sqrt 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hs0_sq_lo
    exact le_of_sq_le_sq hsq (by positivity)
  have hs0_hi : s_top / (8 * Real.sqrt 2) ≤ Real.sqrt (1001 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) := by
    have hsq : (s_top / (8 * Real.sqrt 2)) ^ 2 ≤ (Real.sqrt (1001 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hs0_sq_hi
    exact le_of_sq_le_sq hsq (by positivity)
  -- `531 / 100 ≤ (s_top / r j) ^ 2` across ALL 26 dims
  have hratio_sq : ∀ j : Fin m, (531 / 100 : ℝ) ≤ (s_top / r j) ^ 2 := fun j => by
    have hr_ub : (r j) ^ 2 ≤ (((dimEntry m).bNum : ℝ) / 10000) ^ 2 := by
      rw [hr_sq, div_le_iff₀ hscale_pos]
      have h := hub_eq j.val j.isLt; linarith only [h]
    have hs_lb : (128 * 999 / 1000 : ℝ) * ((dimParams m).s0LightFp32 / (2 : ℝ) ^ 32) ^ 2 ≤ s_top ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hs0_sq_lo (by norm_num : (0 : ℝ) ≤ 128)
      have h2 : 128 * (s_top / (8 * Real.sqrt 2)) ^ 2 = s_top ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      have hs_le : ((dimParams m).s0LightFp32 : ℝ) ≤ (s0Fp32 : ℝ) := by exact_mod_cast hs0Light
      have hsq_le : ((dimParams m).s0LightFp32 / (2 : ℝ) ^ 32) ^ 2 ≤ ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs_le (by positivity)) 2
      have h3 := mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 128 * 999 / 1000)
      linarith only [h1, h2, h3]
    have hcert := s0Light_over_bNum_ge_531 hm40 hm65
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos (hr_pos j))]
    have h1 : (531 / 100 : ℝ) * (((dimEntry m).bNum : ℝ) / 10000) ^ 2 ≤
        (128 * 999 / 1000 : ℝ) * ((dimParams m).s0LightFp32 / (2 : ℝ) ^ 32) ^ 2 := by
      have hL : (531 / 100 : ℝ) * (((dimEntry m).bNum : ℝ) / 10000) ^ 2 =
          (1000 * 531 * ((dimEntry m).bNum : ℝ) ^ 2 * ((2 : ℝ) ^ 32) ^ 2) / (100 * 1000 * (10000 : ℝ) ^ 2 * ((2 : ℝ) ^ 32) ^ 2) := by
        field_simp
      have hR : (128 * 999 / 1000 : ℝ) * ((dimParams m).s0LightFp32 / (2 : ℝ) ^ 32) ^ 2 =
          (100 * 128 * 999 * ((dimParams m).s0LightFp32 : ℝ) ^ 2 * (10000 : ℝ) ^ 2) / (100 * 1000 * (10000 : ℝ) ^ 2 * ((2 : ℝ) ^ 32) ^ 2) := by
        field_simp
      rw [hL, hR]
      exact div_le_div_of_nonneg_right hcert (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hr_ub (by norm_num : (0 : ℝ) ≤ 531 / 100)
    nlinarith only [h1, h2, hs_lb]
  have hσx_ge : ∀ j : Fin m, (23 / 10 : ℝ) ≤ s_top / r j := fun j =>
    le_of_sq_le_sq ((by norm_num : (23 / 10 : ℝ) ^ 2 ≤ 531 / 100).trans (hratio_sq j))
      (div_nonneg hs_top_pos.le (hr_pos j).le)
  -- `hM_err`: `M_k` error bound
  have hM_err : ∀ i j : Fin m, j < i →
      |((M_k i.val j.val : ℝ) / (2 : ℝ) ^ 126) - (-mu i j)| ≤ (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ) := fun i j hji => by
    have h1 := int_round_ediv_err (-(getS sf (muTriAddr sb i.val j.val) 7)) 257
    have h2 : |((M_k i.val j.val : ℝ) / (2 : ℝ) ^ 126) - (-(getS sf (muTriAddr sb i.val j.val) 7 : ℝ)) / (2 : ℝ) ^ 384| ≤
        (2 : ℝ) ^ (-127 : ℤ) := by
      have hd := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 126)
      have hrew1 : (((-(getS sf (muTriAddr sb i.val j.val) 7) + (2 : ℤ) ^ 257) / (2 : ℤ) ^ (257 + 1) : ℤ) : ℝ) / (2 : ℝ) ^ 126 -
          (((-(getS sf (muTriAddr sb i.val j.val) 7) : ℤ) : ℝ) / (2 : ℝ) ^ (257 + 1)) / (2 : ℝ) ^ 126 =
          ((M_k i.val j.val : ℝ) / (2 : ℝ) ^ 126) - (-(getS sf (muTriAddr sb i.val j.val) 7 : ℝ)) / (2 : ℝ) ^ 384 := by
        dsimp only [M_k]; rw [div_div, ← pow_add, Int.cast_neg]
      have hrew2 : (1 / 2 : ℝ) / (2 : ℝ) ^ 126 = (2 : ℝ) ^ (-127 : ℤ) := by norm_num
      have hd' : |((((-(getS sf (muTriAddr sb i.val j.val) 7) + (2 : ℤ) ^ 257) / (2 : ℤ) ^ (257 + 1) : ℤ) : ℝ) -
            ((-(getS sf (muTriAddr sb i.val j.val) 7) : ℤ) : ℝ) / (2 : ℝ) ^ (257 + 1)) / (2 : ℝ) ^ 126| ≤
          (1 / 2 : ℝ) / (2 : ℝ) ^ 126 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 126)]; exact hd
      rw [sub_div, hrew1, hrew2] at hd'; exact hd'
    have h3 : |(-(getS sf (muTriAddr sb i.val j.val) 7 : ℝ)) / (2 : ℝ) ^ 384 - (-mu i j)| ≤ (2 : ℝ) ^ (-187 : ℤ) := by
      have hQ := (hmu_all i.val i.isLt j.val hji (Nat.lt_of_lt_of_le i.isLt hmk) (Nat.lt_of_lt_of_le j.isLt hmk)).2
      have hR : |(getS sf (muTriAddr sb i.val j.val) 7 : ℝ) / (2 : ℝ) ^ 384 - mu i j| ≤
          4 * ((8 : ℝ) ^ j.val / (2 : ℝ) ^ 384) := by
        simpa only [one_mul, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
          Rat.cast_intCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hQ
      have hneg : -(getS sf (muTriAddr sb i.val j.val) 7 : ℝ) / (2 : ℝ) ^ 384 - (-mu i j) =
          -((getS sf (muTriAddr sb i.val j.val) 7 : ℝ) / (2 : ℝ) ^ 384 - mu i j) := by ring
      rw [hneg, abs_neg]
      have h8 := eight_pow_div_384_le_192 (by omega : j.val < 65)
      calc _ ≤ 4 * (2 : ℝ) ^ (-192 : ℤ) := hR.trans (mul_le_mul_of_nonneg_left h8 (by norm_num))
        _ ≤ (2 : ℝ) ^ (-187 : ℤ) := by norm_num
    have htri := abs_add_le (((M_k i.val j.val : ℝ) / (2 : ℝ) ^ 126) - (-(getS sf (muTriAddr sb i.val j.val) 7 : ℝ)) / (2 : ℝ) ^ 384)
      ((-(getS sf (muTriAddr sb i.val j.val) 7 : ℝ)) / (2 : ℝ) ^ 384 - (-mu i j))
    rw [sub_add_sub_cancel] at htri; linarith only [htri, h2, h3]
  -- `hσrel`: `|(σ_eff j)^(-2) - (s_top / r j)^(-2)| ≤ 2^(-60) * (σ_eff j)^(-2)`
  have hσrel : ∀ j : Fin m, |(σ_eff j) ^ (-2 : ℤ) - (s_top / r j) ^ (-2 : ℤ)| ≤ (2 : ℝ) ^ (-60 : ℤ) * (σ_eff j) ^ (-2 : ℤ) := fun j => by
    set Dfn_j := getU sf (dEntryAddr sb j.val) 14
    set N := ((Dfn_j * PI_136) / 2 ^ 384) / sTopSq
    have hN_lo := (hN_bd j.val j.isLt).1
    have hN_hi := (hN_bd j.val j.isLt).2
    have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN_lo
    have hN_R : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hsTop_posN : 0 < sTopSq := by exact_mod_cast hsTop_pos
    have hkp := step1KleinParam_fields hN_lo hN_hi
    have hsig_inv : (σ_eff j) ^ (-2 : ℤ) = (N : ℝ) / (Real.pi * (2 : ℝ) ^ 104) := by
      dsimp only [σ_eff]; rw [hkp.1, zpow_neg, show (2 : ℤ) = (2 : Nat) from rfl, zpow_natCast,
        Real.sq_sqrt (by positivity), inv_div]
    have hx_inv : (s_top / r j) ^ (-2 : ℤ) = (gsSqR B_LLL j.val / (2 : ℝ) ^ (2 * sp)) * (2 : ℝ) ^ 32 / (sTopSq : ℝ) := by
      rw [zpow_neg, show (2 : ℤ) = (2 : Nat) from rfl, zpow_natCast, div_pow, hs_top_sq, hr_sq, inv_div]
      field_simp [hscale_pos.ne', hsTop_pos.ne', (by positivity : (2 : ℝ) ^ (2 * sp) ≠ 0), (by positivity : (2 : ℝ) ^ 32 ≠ 0)]
    rw [hsig_inv, hx_inv]
    set A : ℝ := (gsSqR B_LLL j.val / (2 : ℝ) ^ (2 * sp))
    have hA_pos : 0 < A := div_pos (gsSqR_pos hdetL j.val) (by positivity)
    have hN_le_real : (N : ℝ) ≤ (Dfn_j : ℝ) * (PI_136 : ℝ) / ((2 : ℝ) ^ 384 * (sTopSq : ℝ)) := by
      have h1 : N * sTopSq * 2 ^ 384 ≤ Dfn_j * PI_136 := by
        have ha : N * sTopSq ≤ (Dfn_j * PI_136) / 2 ^ 384 := Nat.div_mul_le_self _ _
        exact (Nat.mul_le_mul_right _ ha).trans (Nat.div_mul_le_self _ _)
      rw [le_div_iff₀ (by positivity)]
      have hR : (N : ℝ) * (sTopSq : ℝ) * (2 : ℝ) ^ 384 ≤ (Dfn_j : ℝ) * (PI_136 : ℝ) := by exact_mod_cast h1
      linarith only [hR]
    have hN_ge_real : (Dfn_j : ℝ) * (PI_136 : ℝ) / ((2 : ℝ) ^ 384 * (sTopSq : ℝ)) - 2 < (N : ℝ) := by
      have h1 : (Dfn_j * PI_136) / 2 ^ 384 < (N + 1) * sTopSq :=
        (Nat.div_lt_iff_lt_mul hsTop_posN).mp (Nat.lt_succ_self N)
      have h2 : Dfn_j * PI_136 < ((Dfn_j * PI_136) / 2 ^ 384 + 1) * 2 ^ 384 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 384)).mp (Nat.lt_succ_self _)
      have h3 : Dfn_j * PI_136 < (N + 2) * sTopSq * 2 ^ 384 := by
        have h4 : (Dfn_j * PI_136) / 2 ^ 384 + 1 ≤ (N + 2) * sTopSq := by
          calc (Dfn_j * PI_136) / 2 ^ 384 + 1 ≤ (N + 1) * sTopSq := h1
            _ ≤ (N + 1) * sTopSq + sTopSq := Nat.le_add_right _ _
            _ = (N + 2) * sTopSq := by ring
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ h4)
      have hR : (Dfn_j : ℝ) * (PI_136 : ℝ) < ((N : ℝ) + 2) * (sTopSq : ℝ) * (2 : ℝ) ^ 384 := by exact_mod_cast h3
      have hdiv : (Dfn_j : ℝ) * (PI_136 : ℝ) / ((2 : ℝ) ^ 384 * (sTopSq : ℝ)) < (N : ℝ) + 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith only [hR]
      linarith only [hdiv]
    have hD_err_j : |(Dfn_j : ℝ) / (2 : ℝ) ^ 384 - A| ≤ (2 : ℝ) ^ (-192 : ℤ) * A :=
      (hD_eq j.val j.isLt).2.trans (mul_le_mul_of_nonneg_right (eight_pow_div_384_le_192 (by omega)) hA_pos.le)
    have hpi_err : |(PI_136 : ℝ) / (Real.pi * (2 : ℝ) ^ 136) - 1| ≤ (2 : ℝ) ^ (-67 : ℤ) := by
      have hpi := pi_136_approx
      have hpi3 : (3 : ℝ) < Real.pi := by have := Real.pi_gt_d20; linarith
      have hrew : (PI_136 : ℝ) / (Real.pi * (2 : ℝ) ^ 136) - 1 = ((PI_136 : ℝ) / (2 : ℝ) ^ 136 - Real.pi) / Real.pi := by
        field_simp [Real.pi_pos.ne', (by positivity : (2 : ℝ) ^ 136 ≠ 0)]
      rw [hrew, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
      have h2 : (2 : ℝ) ^ (-66 : ℤ) ≤ (2 : ℝ) ^ (-67 : ℤ) * 3 := by norm_num
      nlinarith only [hpi, hpi3, h2]
    set X : ℝ := (Dfn_j : ℝ) / (2 : ℝ) ^ 384
    set Y : ℝ := (PI_136 : ℝ) / (Real.pi * (2 : ℝ) ^ 136)
    have hX_le : X ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * A := by linarith only [(abs_le.mp hD_err_j).2]
    have hX_ge : (1 - (2 : ℝ) ^ (-192 : ℤ)) * A ≤ X := by linarith only [(abs_le.mp hD_err_j).1]
    have hY_le : Y ≤ 1 + (2 : ℝ) ^ (-67 : ℤ) := by linarith only [(abs_le.mp hpi_err).2]
    have hY_ge : 1 - (2 : ℝ) ^ (-67 : ℤ) ≤ Y := by linarith only [(abs_le.mp hpi_err).1]
    have hXY_eq : (Dfn_j : ℝ) * (PI_136 : ℝ) / ((2 : ℝ) ^ 384 * (sTopSq : ℝ)) / (Real.pi * (2 : ℝ) ^ 104) =
        X * Y * (2 : ℝ) ^ 32 / (sTopSq : ℝ) := by
      dsimp only [X, Y]
      have hpow : (2 : ℝ) ^ 136 = (2 : ℝ) ^ 104 * (2 : ℝ) ^ 32 := by rw [← pow_add]
      rw [hpow]; field_simp [Real.pi_pos.ne', hsTop_pos.ne', (by positivity : (2 : ℝ) ^ 384 ≠ 0),
        (by positivity : (2 : ℝ) ^ 104 ≠ 0), (by positivity : (2 : ℝ) ^ 32 ≠ 0)]
    have hXY_lo : (1 - (2 : ℝ) ^ (-66 : ℤ)) * A ≤ X * Y := by
      have h1 : (1 - (2 : ℝ) ^ (-66 : ℤ)) ≤ (1 - (2 : ℝ) ^ (-192 : ℤ)) * (1 - (2 : ℝ) ^ (-67 : ℤ)) := by norm_num
      have h2 : (1 - (2 : ℝ) ^ (-192 : ℤ)) * A * (1 - (2 : ℝ) ^ (-67 : ℤ)) ≤ X * Y :=
        mul_le_mul hX_ge hY_ge (by norm_num) (by linarith only [hX_ge, mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-192 : ℤ)) hA_pos])
      nlinarith only [h1, h2, hA_pos]
    have hXY_hi : X * Y ≤ (1 + (2 : ℝ) ^ (-66 : ℤ)) * A := by
      have h1 : (1 + (2 : ℝ) ^ (-192 : ℤ)) * (1 + (2 : ℝ) ^ (-67 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-66 : ℤ) := by norm_num
      have h2 : X * Y ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * A * (1 + (2 : ℝ) ^ (-67 : ℤ)) :=
        mul_le_mul hX_le hY_le (by linarith only [hY_ge, (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-67 : ℤ))]) (by positivity)
      nlinarith only [h1, h2, hA_pos]
    have hN_2 : (2 : ℝ) ≤ (2 : ℝ) ^ (-75 : ℤ) * (N : ℝ) := by
      have hN76 : ((2 : ℝ) ^ 76) ≤ (N : ℝ) := by exact_mod_cast hN_lo
      calc (2 : ℝ) = (2 : ℝ) ^ (-75 : ℤ) * (2 : ℝ) ^ 76 := by norm_num
        _ ≤ (2 : ℝ) ^ (-75 : ℤ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN76 (by positivity)
    set Q : ℝ := A * (2 : ℝ) ^ 32 / (sTopSq : ℝ)
    set P : ℝ := (N : ℝ) / (Real.pi * (2 : ℝ) ^ 104)
    have hP_pos : 0 < P := div_pos hN_R (by positivity)
    have hP_le : P ≤ (1 + (2 : ℝ) ^ (-66 : ℤ)) * Q := by
      have h1 := div_le_div_of_nonneg_right hN_le_real (by positivity : (0 : ℝ) ≤ Real.pi * (2 : ℝ) ^ 104)
      rw [hXY_eq] at h1
      have h2 : X * Y * (2 : ℝ) ^ 32 / (sTopSq : ℝ) ≤ (1 + (2 : ℝ) ^ (-66 : ℤ)) * Q := by
        dsimp only [Q]
        calc X * Y * (2 : ℝ) ^ 32 / (sTopSq : ℝ)
            ≤ ((1 + (2 : ℝ) ^ (-66 : ℤ)) * A) * (2 : ℝ) ^ 32 / (sTopSq : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hXY_hi (by positivity)) hsTop_pos.le
          _ = (1 + (2 : ℝ) ^ (-66 : ℤ)) * (A * (2 : ℝ) ^ 32 / (sTopSq : ℝ)) := by ring
      exact h1.trans h2
    have hP_ge : (1 - (2 : ℝ) ^ (-66 : ℤ)) * Q - (2 : ℝ) ^ (-75 : ℤ) * P ≤ P := by
      have h1 := div_lt_div_of_pos_right hN_ge_real (by positivity : (0 : ℝ) < Real.pi * (2 : ℝ) ^ 104)
      rw [sub_div, hXY_eq] at h1
      have h2 : (1 - (2 : ℝ) ^ (-66 : ℤ)) * Q ≤ X * Y * (2 : ℝ) ^ 32 / (sTopSq : ℝ) := by
        dsimp only [Q]
        calc (1 - (2 : ℝ) ^ (-66 : ℤ)) * (A * (2 : ℝ) ^ 32 / (sTopSq : ℝ))
            = ((1 - (2 : ℝ) ^ (-66 : ℤ)) * A) * (2 : ℝ) ^ 32 / (sTopSq : ℝ) := by ring
          _ ≤ X * Y * (2 : ℝ) ^ 32 / (sTopSq : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hXY_lo (by positivity)) hsTop_pos.le
      have h3 : (2 : ℝ) / (Real.pi * (2 : ℝ) ^ 104) ≤ (2 : ℝ) ^ (-75 : ℤ) * P := by
        dsimp only [P]; rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hN_2 (by positivity)
      change X * Y * (2 : ℝ) ^ 32 / (sTopSq : ℝ) - 2 / (Real.pi * (2 : ℝ) ^ 104) < P at h1
      exact (sub_le_sub h2 h3).trans h1.le
    rw [abs_le]; constructor
    · have hc : (1 + (2 : ℝ) ^ (-75 : ℤ)) ≤ (1 - (2 : ℝ) ^ (-66 : ℤ)) * (1 + (2 : ℝ) ^ (-60 : ℤ)) := by norm_num
      have hQ_le : (1 - (2 : ℝ) ^ (-66 : ℤ)) * Q ≤ (1 + (2 : ℝ) ^ (-75 : ℤ)) * P := by linarith only [hP_ge]
      have hpos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-66 : ℤ) := by norm_num
      nlinarith only [hQ_le, hc, hpos, hP_pos]
    · have hc : (1 - (2 : ℝ) ^ (-60 : ℤ)) * (1 + (2 : ℝ) ^ (-66 : ℤ)) ≤ 1 := by norm_num
      have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-66 : ℤ) := by norm_num
      nlinarith only [hP_le, hc, hpos, hP_pos]
  -- `23 / 10 ≤ σ_eff j` from `531/100 ≤ (s_top / r j)^2` and `hσrel`
  have hσe_ge : ∀ j : Fin m, (23 / 10 : ℝ) ≤ σ_eff j := fun j => by
    have hkp := step1KleinParam_fields (hN_bd j.val j.isLt).1 (hN_bd j.val j.isLt).2
    have hsig_pos : 0 < σ_eff j := by
      dsimp only [σ_eff]; rw [hkp.1]
      exact Real.sqrt_pos.mpr (div_pos (by positivity) (by exact_mod_cast lt_of_lt_of_le (by positivity) (hN_bd j.val j.isLt).1))
    have hrel := (abs_le.mp (hσrel j)).2
    have hsig_inv : (σ_eff j) ^ (-2 : ℤ) = 1 / (σ_eff j) ^ 2 := by rw [zpow_neg, show (2 : ℤ) = (2 : Nat) from rfl, zpow_natCast, one_div]
    have hx_inv : (s_top / r j) ^ (-2 : ℤ) = 1 / (s_top / r j) ^ 2 := by rw [zpow_neg, show (2 : ℤ) = (2 : Nat) from rfl, zpow_natCast, one_div]
    rw [hsig_inv, hx_inv] at hrel
    have hx_le : 1 / (s_top / r j) ^ 2 ≤ 100 / 531 := by
      rw [show (100 / 531 : ℝ) = 1 / (531 / 100 : ℝ) by norm_num]
      exact one_div_le_one_div_of_le (by norm_num) (hratio_sq j)
    have h1 : (1 - (2 : ℝ) ^ (-60 : ℤ)) * (1 / (σ_eff j) ^ 2) ≤ 100 / 531 := by linarith only [hrel, hx_le]
    have hsq : (23 / 10 : ℝ) ^ 2 ≤ (σ_eff j) ^ 2 := by
      have hc : (23 / 10 : ℝ) ^ 2 * (100 / 531 : ℝ) ≤ 1 - (2 : ℝ) ^ (-60 : ℤ) := by norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (σ_eff j))
      rw [mul_assoc, one_div_mul_cancel (sq_pos_of_pos hsig_pos).ne', mul_one] at h2
      nlinarith only [hc, h2]
    exact le_of_sq_le_sq hsq hsig_pos.le
  -- `hinv`, `hα_lo`, `hα_hi`, `hcMax_lo`, `hcMax_hi` from `step1_kleinParam_sound`
  have hsound : ∀ j : Fin m,
      (P_k j.val).invSig2 = Nat.floor ((Real.pi / (σ_eff j) ^ 2) * (2 : ℝ) ^ 104) ∧
      1 / Real.sqrt 2 ≤ alphaOf (σ_eff j) (P_k j.val).m_j ∧
      alphaOf (σ_eff j) (P_k j.val).m_j ≤ Real.sqrt 2 ∧
      Nat.ceil (cMaxOf (alphaOf (σ_eff j) (P_k j.val).m_j) * (2 : ℝ) ^ 64) + 2 ≤ (P_k j.val).cMaxFp.toNat ∧
      (P_k j.val).cMaxFp.toNat ≤ Nat.ceil (cMaxOf (alphaOf (σ_eff j) (P_k j.val).m_j) * (2 : ℝ) ^ 64) + 3 := fun j => by
    have hkp := step1KleinParam_fields (hN_bd j.val j.isLt).1 (hN_bd j.val j.isLt).2
    have hN_lo := (hN_bd j.val j.isLt).1
    have hN_hi := (hN_bd j.val j.isLt).2
    have hsb := step1_kleinParam_sound hN_lo hN_hi
    have hsig_eq : σ_eff j = Real.sqrt (Real.pi * (2 : ℝ) ^ 104 / ((((getU sf (dEntryAddr sb j.val) 14 * PI_136) / 2 ^ 384) / sTopSq : Nat) : ℝ)) := by
      dsimp only [σ_eff]; rw [hkp.1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hkp.1, hsig_eq]; exact hsb.2.2.2.1
    · rw [hsig_eq, hkp.2.1]; exact hsb.2.2.2.2.1
    · rw [hsig_eq, hkp.2.1]; exact hsb.2.2.2.2.2.1
    · rw [hsig_eq, hkp.2.2, hkp.2.1]; exact hsb.2.2.2.2.2.2.1
    · rw [hsig_eq, hkp.2.2, hkp.2.1]; exact hsb.2.2.2.2.2.2.2
  exact ⟨{
    hd65 := hm65, s_top := s_top, hs_pos := hs_top_pos, r := r, hr_pos := hr_pos, mu := mu
    hmu := fun i j hji => by
      have hQ := (hmu_all i.val i.isLt j.val hji (Nat.lt_of_lt_of_le i.isLt hmk) (Nat.lt_of_lt_of_le j.isLt hmk)).1
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hQ
    hM := hM_err, σ_eff := σ_eff
    hσx_ge := hσx_ge, hσe_ge := hσe_ge, hσrel := hσrel
    hinv := fun j => (hsound j).1, hα_lo := fun j => (hsound j).2.1, hα_hi := fun j => (hsound j).2.2.1
    hcMax_lo := fun j => (hsound j).2.2.2.1, hcMax_hi := fun j => (hsound j).2.2.2.2
  }, rfl, rfl, rfl, ⟨hs0_lo, hs0_hi⟩, hratio_sq⟩

end Submission.Tower
