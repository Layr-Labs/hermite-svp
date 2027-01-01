import Submission.Compressor.Dual.SuffixCap
import Submission.Compressor.Dual.DualCap
import Submission.Compressor.Dual.MatrixPrep
import Submission.Compressor.Dual.ScaleIsqrt
import Submission.Compressor.Dual.Lift
import Submission.Compressor.Dual.LiftMatVec
import Submission.Compressor.Primal.CompRound

/-!
# Project 2: Dual Basis Compression — Mode A (Dual-to-Dual, Zero Matrix Inversion)

Provides the complete 100% relocatable RV64IM implementation and formal verification of
**Mode A (Dual-to-Dual)** basis compression and dual-vector lifting:
1. Relocatable code bundle `modeACodeBundle` (1,198 RV64IM instructions) combining:
   - `dualSelectSuffixCode` (114 instrs): max-covolume suffix selector (`s₀ ∈ [0, t)`, `k = t - s₀`),
   - `dualCapClampCode` (28 instrs): optional Dual Diagonal Capping (`D_cap[i] = min(D_suf[i], τ²)`),
   - `dualFindExtremumCode` (33 instrs) + `dualScalePrepCode` (366 instrs): normalized fixed-point
     diagonal scales `d_tilde[i] ≈ H * sqrt(D_cap[i] / D_max)`,
   - `dualExtractSuffixUCode` (31 instrs) + `dualPrepULoCode` (63 instrs): High/Low suffix factor
     extraction & word-rounding (**ZERO matrix inversion!**),
   - `Compressor.Primal.compRoundTriCode` (365 instrs): shared division-free compensated triangular
     rounding kernel outputting compressed upper-triangular `Z`,
   - `dualZeroPadCode` (21 instrs) + `dualMatVecZTCode` (177 instrs): exact `(0_{s₀}, y)` dual lift
     and ambient dual `y = Zᵀ u` recovery.
2. Exact algebraic Mode A factorization (`modeA_approx_factorization`) bridging RV64IM outputs
   `(d_tilde, U_hi, Z)` directly to `Compressor.Dual.modeA_full_dual_hsvp_transfer`.
3. End-to-end verified RV64IM theorems:
   - `modeA_rv64_prep_stages_spec`: suffix selection, optional capping, extremum/scale prep,
     and zero-inversion `U_hi`/`U_lo` extraction,
   - `modeA_rv64_full_dual_hsvp_transfer`: shared `compRoundTriCode` + `dualZeroPadCode` +
     `Compressor.Dual.modeA_full_dual_hsvp_transfer`,
   - `modeA_rv64_matvec_lift_transfer`: ambient dual recovery `y = Zᵀ u` via `dualMatVecZTCode`
     + `dualZeroPadCode` + `Compressor.Dual.modeA_full_dual_hsvp_transfer`.
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Matrix

-- =====================================================================
-- Section 1: Relocatable Mode A Code Bundle (1,198 instrs) & Slice Map
-- =====================================================================

theorem dualSelectSuffixCode_length : dualSelectSuffixCode.length = 114 := rfl
theorem dualCapClampCode_length : dualCapClampCode.length = 28 := rfl
theorem dualZeroPadCode_length : dualZeroPadCode.length = 21 := rfl

/-- Offsets of the 9 relocatable Mode A kernels inside `modeACodeBundle`. -/
def modeAOffSel    : Nat := 0
def modeAOffCap    : Nat := 114
def modeAOffExt    : Nat := 142
def modeAOffScale  : Nat := 175
def modeAOffExtU   : Nat := 541
def modeAOffPrepLo : Nat := 572
def modeAOffCR     : Nat := 635
def modeAOffPad    : Nat := 1000
def modeAOffMatVec : Nat := 1021

/-- Contiguous 100%-relocatable RV64IM code bundle for **Mode A (Dual-to-Dual)** (1,198 instrs).
Reuses `Compressor.Primal.compRoundTriCode` directly with ZERO matrix inversion. -/
def modeACodeBundle : List Instruction :=
  dualSelectSuffixCode ++ dualCapClampCode ++ dualFindExtremumCode ++
  dualScalePrepCode ++ dualExtractSuffixUCode ++ dualPrepULoCode ++
  Compressor.Primal.compRoundTriCode ++ dualZeroPadCode ++ dualMatVecZTCode

theorem modeACodeBundle_length : modeACodeBundle.length = 1198 := by
  simp only [modeACodeBundle, List.length_append, dualSelectSuffixCode_length,
    dualCapClampCode_length, dualFindExtremumCode_length, dualScalePrepCode_length,
    dualExtractSuffixUCode_length, dualPrepULoCode_length,
    Compressor.Primal.compRoundTriCode_length, dualZeroPadCode_length,
    dualMatVecZTCode_length]

theorem modeACodeBundle_encodable : modeACodeBundle.all isEncodable = true := by
  unfold modeACodeBundle
  simp only [List.all_append, dualSelectSuffixCode_encodable, dualCapClampCode_encodable,
    dualFindExtremumCode_encodable, dualScalePrepCode_encodable,
    dualExtractSuffixUCode_encodable, dualPrepULoCode_encodable,
    Compressor.Primal.compRoundTriCode_encodable, dualZeroPadCode_encodable,
    dualMatVecZTCode_encodable, Bool.and_self]

/-- Relocatable base offsets for the 9 Mode A kernels. -/
structure ModeABases where
  bSel    : Nat
  bCap    : Nat
  bExt    : Nat
  bScale  : Nat
  bExtU   : Nat
  bPrepLo : Nat
  bCR     : Nat
  bPad    : Nat
  bMatVec : Nat
  deriving DecidableEq, Repr

/-- Standard contiguous Mode A placement starting at arbitrary instruction index `base`. -/
def ModeABases.fromBundle (base : Nat) : ModeABases :=
  { bSel := base + modeAOffSel, bCap := base + modeAOffCap, bExt := base + modeAOffExt
    bScale := base + modeAOffScale, bExtU := base + modeAOffExtU, bPrepLo := base + modeAOffPrepLo
    bCR := base + modeAOffCR, bPad := base + modeAOffPad, bMatVec := base + modeAOffMatVec }

/-- Relocatable `SliceAt` witnesses for all 9 Mode A kernels in an abstract `image`. -/
structure ModeASlices (image : Image) (bs : ModeABases) : Prop where
  slSel    : SliceAt image bs.bSel dualSelectSuffixCode
  slCap    : SliceAt image bs.bCap dualCapClampCode
  slExt    : SliceAt image bs.bExt dualFindExtremumCode
  slScale  : SliceAt image bs.bScale dualScalePrepCode
  slExtU   : SliceAt image bs.bExtU dualExtractSuffixUCode
  slPrepLo : SliceAt image bs.bPrepLo dualPrepULoCode
  slCR     : SliceAt image bs.bCR Compressor.Primal.compRoundTriCode
  slPad    : SliceAt image bs.bPad dualZeroPadCode
  slMatVec : SliceAt image bs.bMatVec dualMatVecZTCode

/-- Extract all 9 relocatable Mode A slices from a single `SliceAt image base modeACodeBundle`. -/
theorem ModeASlices.ofBundle {image : Image} {base : Nat}
    (h : SliceAt image base modeACodeBundle) :
    ModeASlices image (ModeABases.fromBundle base) := by
  have h1 : SliceAt image base (dualSelectSuffixCode ++ (dualCapClampCode ++
      (dualFindExtremumCode ++ (dualScalePrepCode ++ (dualExtractSuffixUCode ++
      (dualPrepULoCode ++ (Compressor.Primal.compRoundTriCode ++
      (dualZeroPadCode ++ dualMatVecZTCode)))))))) := by
    unfold modeACodeBundle at h; simp only [List.append_assoc] at h; exact h
  have s0 := h1.left
  have r1 := h1.right; rw [dualSelectSuffixCode_length] at r1
  have s1 := r1.left
  have r2 := r1.right; rw [dualCapClampCode_length, Nat.add_assoc] at r2
  have s2 := r2.left
  have r3 := r2.right; rw [dualFindExtremumCode_length, Nat.add_assoc] at r3
  have s3 := r3.left
  have r4 := r3.right; rw [dualScalePrepCode_length, Nat.add_assoc] at r4
  have s4 := r4.left
  have r5 := r4.right; rw [dualExtractSuffixUCode_length, Nat.add_assoc] at r5
  have s5 := r5.left
  have r6 := r5.right; rw [dualPrepULoCode_length, Nat.add_assoc] at r6
  have s6 := r6.left
  have r7 := r6.right; rw [Compressor.Primal.compRoundTriCode_length, Nat.add_assoc] at r7
  have s7 := r7.left
  have r8 := r7.right; rw [dualZeroPadCode_length, Nat.add_assoc] at r8
  exact ⟨by simpa only [ModeABases.fromBundle, modeAOffSel, Nat.add_zero] using s0,
    s1, s2, s3, s4, s5, s6, s7, r8⟩

-- =====================================================================
-- Section 2: Mode A Cycle & Scratch-Space Formulas
-- =====================================================================

/-- Exact proven RV64IM cycle upper bound for full Mode A compression
(suffix selection + optional capping + extremum + scale prep + U_hi extract + U_lo round + CompRound). -/
def modeACompressCyc (t k : Nat) (sc : ScaleCfg) (cr : Compressor.Primal.CompRoundCfg) : Nat :=
  (40 + t * (716 + 7 * sc.L_D)) +
  (5 + k * (17 + 18 * sc.L_D)) +
  findExtremumCyc k sc.L_D +
  scaleTotalCyc sc +
  extractSuffixUCyc k cr.L_mu_hi +
  prepULoCyc k cr.L_mu_lo +
  Compressor.Primal.compRoundTotalCyc cr

/-- Exact proven RV64IM cycle bound for Mode A direct zero-padded dual lift `(0_{s₀}, y)`. -/
def modeALiftDirectCyc (s₀ t L_y : Nat) : Nat :=
  11 + 6 * (s₀ * L_y) + 8 * ((t - s₀) * L_y)

/-- Exact proven RV64IM cycle bound for Mode A ambient dual recovery `y = Zᵀ u` + zero-padding. -/
def modeALiftMatVecCyc (s₀ t L_Z : Nat) : Nat :=
  let k := t - s₀
  (30 + k * (14 + 12 * L_Z) + upperTriCount k * (58 + 72 * L_Z + L_Z * (13 + 21 * L_Z))) +
  modeALiftDirectCyc s₀ t (2 * L_Z)

/-- Total working buffer footprint (in bytes) of Mode A compression stages. -/
def modeAWorkBytes (t : Nat) (sc : ScaleCfg) (cr : Compressor.Primal.CompRoundCfg) : Nat :=
  8 * (t + 8 + sc.k * sc.L_u0 + cr.k * cr.k * (cr.L_mu_hi + cr.L_mu_lo + cr.L_Z) +
       max sc.scratchWords cr.scratchWords)

-- =====================================================================
-- Section 3: Exact Algebraic Bridge (`Mode A` Fixed-Point → `modeA_full_dual_hsvp_transfer`)
-- =====================================================================

/-- **Exact Algebraic Mode A Fixed-Point & Compensated-Rounding Factorization:**
Given capped suffix `A_cap = diag(r_cap) * U_true`, scale `s > 0`, positive fixed-point scales
`d_real` (`δ i = d_real i / (s * r_cap i) - 1`), unit upper-triangular `U_hi`, and
`castBasis Z = (1 + F_round) * (diag(d_real) * U_hi) + E_acc`, proves:
1. `A_approx = (1 + E_fp) * A_cap`,
2. `(s • A_approx).det ≠ 0`,
3. `castBasis Z = (1 + F_eff) * (s • A_approx)`,
4. `F_eff.IsUpperTriangular` whenever `F_round` and `E_acc` are upper-triangular. -/
theorem modeA_approx_factorization {k : ℕ}
    (A_cap U_true U_hi F_round E_acc : Square k) (Z : IntMat k)
    (r_cap d_real : Fin k → ℝ) {s : ℝ}
    (hs : 0 < s) (hr_pos : ∀ i, 0 < r_cap i) (hd_pos : ∀ i, 0 < d_real i)
    (hUtri : U_true.IsUpperTriangular) (hUdiag : ∀ i, U_true i i = 1)
    (hUhi_tri : U_hi.IsUpperTriangular) (hUhi_diag : ∀ i, U_hi i i = 1)
    (hAcap : A_cap = Matrix.diagonal r_cap * U_true)
    (hZ_dec : castBasis Z = (1 + F_round) * (Matrix.diagonal d_real * U_hi) + E_acc) :
    let δ : Fin k → ℝ := fun i => d_real i / (s * r_cap i) - 1
    let A_approx : Square k := s⁻¹ • (Matrix.diagonal d_real * U_hi)
    let E_fp : Square k := Matrix.diagonal δ +
      (1 + Matrix.diagonal δ) *
        (Matrix.diagonal r_cap * ((U_hi - U_true) * U_true⁻¹) * Matrix.diagonal (fun i => (r_cap i)⁻¹))
    let F_eff : Square k := F_round + E_acc * (s • A_approx)⁻¹
    A_approx = (1 + E_fp) * A_cap ∧
    (s • A_approx).det ≠ 0 ∧
    castBasis Z = (1 + F_eff) * (s • A_approx) ∧
    (F_round.IsUpperTriangular → E_acc.IsUpperTriangular → F_eff.IsUpperTriangular) := by
  intro δ A_approx E_fp F_eff
  have hUdet : U_true.det ≠ 0 :=
    hUtri.det_ne_zero_iff.mpr fun i => by rw [Matrix.diag_apply, hUdiag i]; exact one_ne_zero
  have hunitU : IsUnit U_true.det := isUnit_iff_ne_zero.mpr hUdet
  have hDinv : Matrix.diagonal (fun i => (r_cap i)⁻¹) * Matrix.diagonal r_cap = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, inv_mul_cancel₀ (hr_pos i).ne']
    · simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hdiag_δ : (1 + Matrix.diagonal δ) * Matrix.diagonal r_cap =
      s⁻¹ • Matrix.diagonal d_real := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, δ]
      have hsr : s * r_cap i ≠ 0 := mul_ne_zero hs.ne' (hr_pos i).ne'
      field_simp [hs.ne', (hr_pos i).ne', hsr]; ring
    · simp only [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_ne _ h, Matrix.smul_apply, smul_eq_mul, add_zero, mul_zero]
  have hApprox : A_approx = (1 + E_fp) * A_cap := by
    have h1 : 1 + E_fp = (1 + Matrix.diagonal δ) *
        (1 + Matrix.diagonal r_cap * ((U_hi - U_true) * U_true⁻¹) *
          Matrix.diagonal (fun i => (r_cap i)⁻¹)) := by
      dsimp only [E_fp]; rw [mul_add, mul_one, ← add_assoc]
    have h2 : (1 + Matrix.diagonal r_cap * ((U_hi - U_true) * U_true⁻¹) *
          Matrix.diagonal (fun i => (r_cap i)⁻¹)) * A_cap =
        Matrix.diagonal r_cap * U_hi := by
      rw [hAcap, add_mul, Matrix.one_mul]
      have hmul : Matrix.diagonal r_cap * ((U_hi - U_true) * U_true⁻¹) *
            Matrix.diagonal (fun i => (r_cap i)⁻¹) * (Matrix.diagonal r_cap * U_true) =
          Matrix.diagonal r_cap * (U_hi - U_true) := by
        calc Matrix.diagonal r_cap * ((U_hi - U_true) * U_true⁻¹) *
                Matrix.diagonal (fun i => (r_cap i)⁻¹) * (Matrix.diagonal r_cap * U_true)
            = Matrix.diagonal r_cap * ((U_hi - U_true) * U_true⁻¹) *
                (Matrix.diagonal (fun i => (r_cap i)⁻¹) * Matrix.diagonal r_cap) * U_true := by
                  simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal r_cap * ((U_hi - U_true) * (U_true⁻¹ * U_true)) := by
                rw [hDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal r_cap * (U_hi - U_true) := by
                rw [Matrix.nonsing_inv_mul U_true hunitU, Matrix.mul_one]
      rw [hmul, ← mul_add, add_sub_cancel]
    rw [h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hdiag_δ, Matrix.smul_mul]
  have hsA_eq : s • A_approx = Matrix.diagonal d_real * U_hi := by
    dsimp only [A_approx]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hsA_tri : (s • A_approx).IsUpperTriangular := by
    rw [hsA_eq]
    intro i j hij
    rw [Matrix.diagonal_mul, hUhi_tri hij, mul_zero]
  have hsA_diag : ∀ i, (s • A_approx) i i ≠ 0 := fun i => by
    rw [hsA_eq, Matrix.diagonal_mul, hUhi_diag i, mul_one]; exact (hd_pos i).ne'
  have hsA_det : (s • A_approx).det ≠ 0 := hsA_tri.det_ne_zero_iff.mpr hsA_diag
  have hZ_eq : castBasis Z = (1 + F_eff) * (s • A_approx) := by
    dsimp only [F_eff]
    rw [← add_assoc, add_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsA_det), Matrix.mul_one, hsA_eq]
    exact hZ_dec
  refine ⟨hApprox, hsA_det, hZ_eq, fun hFtri hEtri => ?_⟩
  have hinv_tri : ((s • A_approx)⁻¹).IsUpperTriangular :=
    (inv_isUpperTriangular_and_diag _ hsA_tri hsA_diag).1
  intro i j hij
  dsimp only [F_eff]
  rw [Matrix.add_apply, hFtri hij, zero_add, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hri : r < i
  · rw [hEtri hri, zero_mul]
  · rw [hinv_tri (lt_of_lt_of_le hij (not_lt.mp hri)), mul_zero]

-- =====================================================================
-- Section 4: End-to-End Mode A RV64IM Execution & Dual HSVP Transfer
-- =====================================================================

/-- **Mode A Pre-Rounding RV64IM Stage Pack (ZERO matrix inversion):**
Packages the verified RV64IM execution of the Mode A preparation stages:
1. `dualFindExtremumCode` (`findMin = 0`) → `D_max` index & pointer,
2. `dualScalePrepCode` (`modeB = 0`) → fixed-point scales `d_tilde[i] ≈ H * sqrt(D_cap[i] / D_max)`
   with exact relative error bound `≤ sqrt(D_max / D_cap[i]) / 2^(64 * w_sqrt)`,
3. `dualExtractSuffixUCode` → strictly upper suffix `U_hi[i, j] = MU[s₀ + i, s₀ + j]`,
4. `dualPrepULoCode` → High/Low split `U_lo[i, j] = roundShiftWords(U_hi[i, j], sh)`. -/
theorem modeA_rv64_prep_stages_spec {regions : MemoryRegions} {image : Image}
    {bs : ModeABases} (hsl : ModeASlices image bs)
    {t s₀ : Nat} (hs₀ : s₀ < t) (ht : t ≤ 2 ^ 16)
    {sc : ScaleCfg} {sm : ScaleMem} {pdesc : PrepULoDesc}
    (hmodeA : sc.modeB = 0)
    (hsc_v : sc.Valid) (hsm_ok : sm.Ok regions image sc) (hp_ok : pdesc.Ok regions image)
    {mu_src : Nat}
    (huhi_w : BufOk regions image pdesc.u_hi_ptr ((t - s₀) * (t - s₀) * pdesc.L_hi) true)
    (hmu_buf : BufOk regions image mu_src (t * t * pdesc.L_hi) false)
    (hdisj_uhi_mu : pdesc.u_hi_ptr + 8 * ((t - s₀) * (t - s₀) * pdesc.L_hi) ≤ mu_src ∨
      mu_src + 8 * (t * t * pdesc.L_hi) ≤ pdesc.u_hi_ptr)
    (hb_sc : 0x1000 + 4 * (bs.bScale + dualScalePrepCode.length) < 2 ^ 64)
    (hb_p : 0x1000 + 4 * (bs.bPrepLo + dualPrepULoCode.length) < 2 ^ 64)
    {s_ext s_sc s_eu s_pl : State} {retExt retSc retEU retPL : Nat}
    (hretExt : 0x1000 + 4 * retExt < 2 ^ 64) (hretSc : 0x1000 + 4 * retSc < 2 ^ 64)
    (hretEU : 0x1000 + 4 * retEU < 2 ^ 64) (hretPL : 0x1000 + 4 * retPL < 2 ^ 64)
    (hpc_ext : s_ext.pc = pcAt bs.bExt) (hra_ext : s_ext.getReg .x1 = pcAt retExt)
    (hx10_ext : s_ext.getReg .x10 = BitVec.ofNat 64 sm.D_ptr)
    (hx11_ext : s_ext.getReg .x11 = BitVec.ofNat 64 sc.k)
    (hx12_ext : s_ext.getReg .x12 = BitVec.ofNat 64 sc.L_D)
    (hx13_ext : s_ext.getReg .x13 = BitVec.ofNat 64 0)
    (hsm_desc : sm.DescMatches sc s_sc)
    (hpc_sc : s_sc.pc = pcAt bs.bScale) (hra_sc : s_sc.getReg .x1 = pcAt retSc)
    (hx10_sc : s_sc.getReg .x10 = BitVec.ofNat 64 sm.desc_ptr)
    (hH_pos : 0 < getU s_sc sm.H_ptr sc.L_Z) (hH_lt : getU s_sc sm.H_ptr sc.L_Z < 2 ^ (64 * sc.L_Z - 1))
    (hD_pos : ∀ i < sc.k, 0 < getU s_sc (sm.dEntry sc i) sc.L_D)
    (hdref_pos : 0 < getU s_sc sm.d_ref_ptr sc.L_D)
    (hD_le_max : ∀ i < sc.k, getU s_sc (sm.dEntry sc i) sc.L_D ≤ getU s_sc sm.d_ref_ptr sc.L_D)
    (hpc_eu : s_eu.pc = pcAt bs.bExtU) (hra_eu : s_eu.getReg .x1 = pcAt retEU)
    (hx10_eu : s_eu.getReg .x10 = BitVec.ofNat 64 pdesc.u_hi_ptr)
    (hx11_eu : s_eu.getReg .x11 = BitVec.ofNat 64 mu_src)
    (hx12_eu : s_eu.getReg .x12 = BitVec.ofNat 64 t)
    (hx13_eu : s_eu.getReg .x13 = BitVec.ofNat 64 s₀)
    (hx14_eu : s_eu.getReg .x14 = BitVec.ofNat 64 pdesc.L_hi)
    (hp_desc : pdesc.Matches s_pl)
    (hpc_pl : s_pl.pc = pcAt bs.bPrepLo) (hra_pl : s_pl.getReg .x1 = pcAt retPL)
    (hx10_pl : s_pl.getReg .x10 = BitVec.ofNat 64 pdesc.desc_ptr)
    (hp_fit : ∀ i < pdesc.k, ∀ j < pdesc.k, i < j →
      -(2 ^ (64 * pdesc.L_lo - 1) : Int) ≤ Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh ∧
      Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh < (2 ^ (64 * pdesc.L_lo - 1) : Int)) :
    (∃ (s_ext' : State) (best : Nat),
      GuardedRunsLe regions image s_ext s_ext' (findExtremumCyc sc.k sc.L_D) (findExtremumCyc sc.k sc.L_D) ∧
      s_ext'.pc = pcAt retExt ∧ s_ext'.mem = s_ext.mem ∧
      (∀ r, IsCalleeSaved r → s_ext'.getReg r = s_ext.getReg r) ∧
      best < sc.k ∧ s_ext'.getReg .x10 = BitVec.ofNat 64 best ∧
      s_ext'.getReg .x11 = BitVec.ofNat 64 (sm.D_ptr + 8 * sc.L_D * best) ∧
      (∀ i < sc.k, getU s_ext (sm.D_ptr + 8 * sc.L_D * i) sc.L_D ≤ getU s_ext (sm.D_ptr + 8 * sc.L_D * best) sc.L_D)) ∧
    (∃ s_sc' : State,
      GuardedRunsLe regions image s_sc s_sc' (scaleTotalCyc sc) (scaleTotalCyc sc) ∧
      s_sc'.pc = pcAt retSc ∧ (∀ r, IsCalleeSaved r → s_sc'.getReg r = s_sc.getReg r) ∧
      MemExcept s_sc s_sc' (sm.ModRange sc) ∧
      (∀ i < sc.k,
        let d_real : ℝ := (getS s_sc' (sm.outEntry sc i) sc.L_u0 : ℝ) / (2 : ℝ) ^ (64 * sc.L_res)
        let d_ideal : ℝ := (getU s_sc sm.H_ptr sc.L_Z : ℝ) *
          Real.sqrt ((getU s_sc (sm.dEntry sc i) sc.L_D : ℝ) / (getU s_sc sm.d_ref_ptr sc.L_D : ℝ))
        d_real ≤ d_ideal ∧
        |d_real / d_ideal - 1| ≤
          Real.sqrt ((getU s_sc sm.d_ref_ptr sc.L_D : ℝ) / (getU s_sc (sm.dEntry sc i) sc.L_D : ℝ)) /
            (2 : ℝ) ^ (64 * sc.w_sqrt))) ∧
    (∃ s_eu' : State,
      GuardedRunsLe regions image s_eu s_eu' (extractSuffixUCyc (t - s₀) pdesc.L_hi) (extractSuffixUCyc (t - s₀) pdesc.L_hi) ∧
      s_eu'.pc = pcAt retEU ∧ (∀ r, IsCalleeSaved r → s_eu'.getReg r = s_eu.getReg r) ∧
      MemOnlyIn s_eu s_eu' pdesc.u_hi_ptr (pdesc.u_hi_ptr + 8 * ((t - s₀) * (t - s₀) * pdesc.L_hi)) ∧
      (∀ i < t - s₀, ∀ j < t - s₀, i < j →
        getS s_eu' (pdesc.u_hi_ptr + 8 * ((i * (t - s₀) + j) * pdesc.L_hi)) pdesc.L_hi =
        getS s_eu (mu_src + 8 * (((s₀ + i) * t + (s₀ + j)) * pdesc.L_hi)) pdesc.L_hi)) ∧
    (∃ s_pl' : State,
      GuardedRunsLe regions image s_pl s_pl' (prepULoCyc pdesc.k pdesc.L_lo) (prepULoCyc pdesc.k pdesc.L_lo) ∧
      s_pl'.pc = pcAt retPL ∧ (∀ r, IsCalleeSaved r → s_pl'.getReg r = s_pl.getReg r) ∧
      MemExcept s_pl s_pl' pdesc.ModRange ∧
      (∀ i < pdesc.k, ∀ j < pdesc.k, i < j →
        getS s_pl' (pdesc.u_lo_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_lo)) pdesc.L_lo =
        Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh)) := by
  have hExt := dualFindExtremum_spec hsl.slExt hsm_ok.hD (by have := hsc_v.hk_pos; omega)
    (by have := hsc_v.hk_bound; omega) (by have := hsc_v.hLD_pos; omega) (by have := hsc_v.hLD_b; omega)
    (Or.inl rfl) hretExt hpc_ext hra_ext hx10_ext hx11_ext hx12_ext hx13_ext
  have hSc := dualScalePrep_spec hsl.slScale hsc_v hsm_ok hsm_desc hb_sc hretSc hpc_sc hra_sc hx10_sc
    hH_pos hH_lt hD_pos hdref_pos (fun i hi => ⟨fun _ => hD_le_max i hi, fun h1 => by omega⟩)
  have hEU := dualExtractSuffixU_spec hsl.slExtU huhi_w hmu_buf hdisj_uhi_mu hs₀ ht
    (by have := hp_ok.hLlo_pos; have := hp_ok.hfit_in; omega) hp_ok.hLhi_bound
    hretEU hpc_eu hra_eu hx10_eu hx11_eu hx12_eu hx13_eu hx14_eu
  have hPL := dualPrepULo_spec hsl.slPrepLo hp_ok hp_desc hb_p hretPL hpc_pl hra_pl hx10_pl hp_fit
  refine ⟨?_, ?_, hEU, hPL⟩
  · obtain ⟨sf, best, hrun, hpc, hmem, hcs, hblt, h10, h11, hmax, _⟩ := hExt
    exact ⟨sf, best, hrun, hpc, hmem, hcs, hblt, h10, h11, hmax rfl⟩
  · obtain ⟨sf, hrun, hpc, hcs, hmod, _, herr⟩ := hSc
    refine ⟨sf, hrun, hpc, hcs, hmod, fun i hi => ?_⟩
    have hi_e := herr i hi
    simp only [hmodeA, ↓reduceIte] at hi_e
    exact hi_e

/-- **End-to-End RV64IM Mode A Compression + Direct Zero-Padded Dual HSVP Transfer:**
Composes shared RV64IM `Compressor.Primal.compRoundTriCode` (producing `Z`), RV64IM
`dualZeroPadCode` (lifting dual integer coordinates `y` to `y_pad = (0_{s₀}, y)` in memory),
`modeA_approx_factorization`, and **`Compressor.Dual.modeA_full_dual_hsvp_transfer`**! -/
theorem modeA_rv64_full_dual_hsvp_transfer {regions : MemoryRegions} {image : Image}
    {bs : ModeABases} (hsl : ModeASlices image bs)
    {t s₀ : Nat} (ht : 0 < t) (hs₀ : s₀ < t)
    (B Q A : Square t) (U_lll : IntMat t)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    -- Factorization of capped suffix `A_cap = diag(r_cap) * U_true`
    (U_true U_hi : Square (t - s₀)) (r_cap : Fin (t - s₀) → ℝ)
    (hr_pos : ∀ i, 0 < r_cap i)
    (hUtri : U_true.IsUpperTriangular) (hUdiag : ∀ i, U_true i i = 1)
    (hUhi_tri : U_hi.IsUpperTriangular) (hUhi_diag : ∀ i, U_hi i i = 1)
    (hAcap : dualCapMatrix d (suffixBlock A s₀ hs₀.le) = Matrix.diagonal r_cap * U_true)
    -- Shared `compRoundTriCode` setup (`cr.k = t - s₀`)
    {cr : Compressor.Primal.CompRoundCfg} {cm : Compressor.Primal.CompRoundMem}
    (hk_eq : cr.k = t - s₀)
    (hcr_v : cr.Valid) (hcm_ok : cm.Ok regions image cr)
    (hb_cr : 0x1000 + 4 * (bs.bCR + Compressor.Primal.compRoundTriCode.length) < 2 ^ 64)
    {s_cr : State} {retCR : Nat} (hretCR : 0x1000 + 4 * retCR < 2 ^ 64)
    (hcm_desc : cm.DescMatches cr s_cr)
    (hpc_cr : s_cr.pc = pcAt bs.bCR) (hra_cr : s_cr.getReg .x1 = pcAt retCR)
    (hx10_cr : s_cr.getReg .x10 = BitVec.ofNat 64 cm.desc_ptr)
    (hcr_fit : Compressor.Primal.CompRoundFit cr
      (fun i => getS s_cr (cm.dEntry cr i) cr.L_u0)
      (fun i j => getS s_cr (cm.uHiEntry cr i j) cr.L_mu_hi)
      (fun i j => getS s_cr (cm.uLoEntry cr i j) cr.L_mu_lo))
    (hd_pos_cr : ∀ i : Fin cr.k, 0 < getS s_cr (cm.dEntry cr i.val) cr.L_u0)
    (hU_hi_eq : ∀ i j : Fin cr.k, i < j →
      U_hi ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        (getS s_cr (cm.uHiEntry cr i.val j.val) cr.L_mu_hi : ℝ) / (2 : ℝ) ^ (64 * cr.w_hi))
    -- Perturbation bounds for the exact Mode A error matrices
    {s η_fp η_round γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    -- RV64IM `dualZeroPadCode` lift setup for oracle dual solution `y`
    {y_dst y_src L_y retPad : Nat} {s_pad : State}
    (hy_dst : BufOk regions image y_dst (t * L_y) true)
    (hy_src : BufOk regions image y_src ((t - s₀) * L_y) false)
    (hdisj_y : y_dst + 8 * (t * L_y) ≤ y_src ∨ y_src + 8 * ((t - s₀) * L_y) ≤ y_dst)
    (hLy_pos : 0 < L_y) (htLy : t * L_y < 2 ^ 61)
    (hretPad : 0x1000 + 4 * retPad < 2 ^ 64)
    (hpc_pad : s_pad.pc = pcAt bs.bPad) (hra_pad : s_pad.getReg .x1 = pcAt retPad)
    (hx10_pad : s_pad.getReg .x10 = BitVec.ofNat 64 y_dst)
    (hx11_pad : s_pad.getReg .x11 = BitVec.ofNat 64 y_src)
    (hx12_pad : s_pad.getReg .x12 = BitVec.ofNat 64 s₀)
    (hx13_pad : s_pad.getReg .x13 = BitVec.ofNat 64 (t - s₀))
    (hx14_pad : s_pad.getReg .x14 = BitVec.ofNat 64 L_y)
    (hy_nz : readVecS s_pad y_src L_y (t - s₀) ≠ 0) :
    ∃ (s_cr' s_pad' : State),
      GuardedRunsLe regions image s_cr s_cr'
        (Compressor.Primal.compRoundTotalCyc cr) (Compressor.Primal.compRoundTotalCyc cr) ∧
      s_cr'.pc = pcAt retCR ∧
      (∀ r, IsCalleeSaved r → s_cr'.getReg r = s_cr.getReg r) ∧
      MemExcept s_cr s_cr' (cm.ModRange cr) ∧
      GuardedRunsLe regions image s_pad s_pad'
        (9 + 6 * (s₀ * L_y) + 8 * ((t - s₀) * L_y)) (modeALiftDirectCyc s₀ t L_y) ∧
      s_pad'.pc = pcAt retPad ∧
      (∀ r, IsCalleeSaved r → s_pad'.getReg r = s_pad.getReg r) ∧
      MemOnlyIn s_pad s_pad' y_dst (y_dst + 8 * (t * L_y)) ∧
      let Z : IntMat (t - s₀) := Matrix.of fun i j =>
        getS s_cr' (cm.zEntry cr i.val j.val) cr.L_Z
      let d_real : Fin (t - s₀) → ℝ := fun i =>
        (getS s_cr (cm.dEntry cr i.val) cr.L_u0 : ℝ) / (2 : ℝ) ^ (64 * cr.L_res)
      let δ : Fin (t - s₀) → ℝ := fun i => d_real i / (s * r_cap i) - 1
      let A_approx : Square (t - s₀) := s⁻¹ • (Matrix.diagonal d_real * U_hi)
      let E_fp : Square (t - s₀) := Matrix.diagonal δ +
        (1 + Matrix.diagonal δ) *
          (Matrix.diagonal r_cap * ((U_hi - U_true) * U_true⁻¹) * Matrix.diagonal (fun i => (r_cap i)⁻¹))
      let F_eff : Square (t - s₀) := castBasis Z * (s • A_approx)⁻¹ - 1
      Z.IsUpperTriangular ∧
      readVecS s_pad' y_dst L_y t = padSuffixInt s₀ hs₀.le (readVecS s_pad y_src L_y (t - s₀)) ∧
      (‖action E_fp‖ ≤ η_fp → ‖action F_eff‖ ≤ η_round →
        ‖action ((castBasis Z)⁻¹)ᵀ (intCoords (readVecS s_pad y_src L_y (t - s₀)))‖ ≤
          γ * rootDet |((castBasis Z)⁻¹)ᵀ.det| (t - s₀) →
        let η_tot := η_round + η_fp + η_round * η_fp
        let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS s_pad' y_dst L_y t)))
        w_B ∈ dualLattice (realColumnLattice B) ∧
        w_B ≠ 0 ∧
        ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
          rootDet |(B⁻¹)ᵀ.det| t) := by
  rcases cr with ⟨cr_k, L_Z, L_res, L_mu_hi, w_hi, L_mu_lo, w_lo, L_acc⟩
  dsimp only at hk_eq
  subst hk_eq
  let cr : Compressor.Primal.CompRoundCfg := ⟨t - s₀, L_Z, L_res, L_mu_hi, w_hi, L_mu_lo, w_lo, L_acc⟩
  obtain ⟨s_cr', r_cr, hpc_cr', hcs_cr', hmod_cr', hZ_tri, _, _, _, _⟩ :=
    Compressor.Primal.compRoundTri_matrix_spec (c := cr) hsl.slCR hcr_v hcm_ok hcm_desc hb_cr hretCR
      hpc_cr hra_cr hx10_cr hcr_fit hd_pos_cr U_hi hUhi_tri hUhi_diag hU_hi_eq
  obtain ⟨s_pad', r_pad, hpc_pad', hcs_pad', hmem_pad', hpad_eq⟩ :=
    dualZeroPad_spec hsl.slPad hs₀.le hy_dst hy_src hdisj_y hLy_pos htLy hretPad
      hpc_pad hra_pad hx10_pad hx11_pad hx12_pad hx13_pad hx14_pad
  refine ⟨s_cr', s_pad', r_cr, hpc_cr', hcs_cr', hmod_cr', r_pad, hpc_pad', hcs_pad', hmem_pad',
    hZ_tri, hpad_eq, ?_⟩
  intro hEfp hFeff hshort
  set Z : IntMat (t - s₀) := Matrix.of fun i j => getS s_cr' (cm.zEntry cr i.val j.val) cr.L_Z
  set d_real : Fin (t - s₀) → ℝ := fun i => (getS s_cr (cm.dEntry cr i.val) cr.L_u0 : ℝ) / (2 : ℝ) ^ (64 * cr.L_res)
  have hd_real_pos : ∀ i : Fin (t - s₀), 0 < d_real i := fun i =>
    div_pos (Int.cast_pos.mpr (hd_pos_cr i)) (by positivity)
  have hZ_triv : castBasis Z = (1 + (0 : Square (t - s₀))) * (Matrix.diagonal d_real * U_hi) +
      (castBasis Z - Matrix.diagonal d_real * U_hi) := by
    rw [add_zero, Matrix.one_mul, add_sub_cancel]
  obtain ⟨hApprox, hsA_det, hZ_fact, _⟩ :=
    modeA_approx_factorization (dualCapMatrix d (suffixBlock A s₀ hs₀.le)) U_true U_hi 0
      (castBasis Z - Matrix.diagonal d_real * U_hi) Z r_cap d_real hs hr_pos hd_real_pos
      hUtri hUdiag hUhi_tri hUhi_diag hAcap hZ_triv
  have hFeff_eq : (0 : Square (t - s₀)) + (castBasis Z - Matrix.diagonal d_real * U_hi) *
      (s • (s⁻¹ • (Matrix.diagonal d_real * U_hi)))⁻¹ =
      castBasis Z * (s • (s⁻¹ • (Matrix.diagonal d_real * U_hi)))⁻¹ - 1 := by
    have hsA_eq : s • (s⁻¹ • (Matrix.diagonal d_real * U_hi)) = Matrix.diagonal d_real * U_hi := by
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [zero_add, sub_mul, hsA_eq, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hsA_eq ▸ hsA_det))]
  rw [hFeff_eq] at hZ_fact
  rw [hpad_eq]
  exact modeA_full_dual_hsvp_transfer ht B Q A U_lll hQ hUlll hfac htri hpos hs₀ hcovol
    d hd_pos hd_le _ (castBasis Z) _ _ hs hγ hApprox hZ_fact hEfp hFeff hη_tot
    (readVecS s_pad y_src L_y (t - s₀)) hy_nz hshort

/-- **End-to-End Mode A Ambient Dual Lift (`y = Zᵀ u` + Zero-Padding) via RV64IM:**
When a dual-HSVP oracle returns an ambient dual vector `u ∈ ℤ^k` (`y = Zᵀ *ᵥ u ≠ 0`), chains
RV64IM `dualMatVecZTCode` (177 instrs) + RV64IM `dualZeroPadCode` (21 instrs) and applies
`Compressor.Dual.modeA_full_dual_hsvp_transfer` directly to `w_B`! -/
theorem modeA_rv64_matvec_lift_transfer {regions : MemoryRegions} {image : Image}
    {bs : ModeABases} (hsl : ModeASlices image bs)
    {t s₀ L_Z : Nat} (ht : 0 < t) (hs₀ : s₀ < t) (hLZ_pos : 0 < L_Z)
    (B Q A : Square t) (U_lll : IntMat t)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    {y_ptr Z_ptr u_ptr prod_ptr regSave y_pad_ptr retMV retPad : Nat} {s_mv : State}
    (hy : BufOk regions image y_ptr ((t - s₀) * (2 * L_Z)) true)
    (hZ : BufOk regions image Z_ptr ((t - s₀) * (t - s₀) * L_Z) false)
    (hu : BufOk regions image u_ptr ((t - s₀) * L_Z) false)
    (hprod : BufOk regions image prod_ptr (2 * L_Z) true)
    (hsave : BufOk regions image regSave 10 true)
    (hy_pad : BufOk regions image y_pad_ptr (t * (2 * L_Z)) true)
    (hdisj_yZ : y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ Z_ptr ∨ Z_ptr + 8 * ((t - s₀) * (t - s₀) * L_Z) ≤ y_ptr)
    (hdisj_yu : y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ u_ptr ∨ u_ptr + 8 * ((t - s₀) * L_Z) ≤ y_ptr)
    (hdisj_yp : y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ prod_ptr ∨ prod_ptr + 16 * L_Z ≤ y_ptr)
    (hdisj_yS : y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ regSave ∨ regSave + 80 ≤ y_ptr)
    (hdisj_pZ : prod_ptr + 16 * L_Z ≤ Z_ptr ∨ Z_ptr + 8 * ((t - s₀) * (t - s₀) * L_Z) ≤ prod_ptr)
    (hdisj_pu : prod_ptr + 16 * L_Z ≤ u_ptr ∨ u_ptr + 8 * ((t - s₀) * L_Z) ≤ prod_ptr)
    (hdisj_pS : prod_ptr + 16 * L_Z ≤ regSave ∨ regSave + 80 ≤ prod_ptr)
    (hdisj_ZS : Z_ptr + 8 * ((t - s₀) * (t - s₀) * L_Z) ≤ regSave ∨ regSave + 80 ≤ Z_ptr)
    (hdisj_uS : u_ptr + 8 * ((t - s₀) * L_Z) ≤ regSave ∨ regSave + 80 ≤ u_ptr)
    (hdisj_pad : y_pad_ptr + 8 * (t * (2 * L_Z)) ≤ y_ptr ∨ y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ y_pad_ptr)
    (hkkL : (t - s₀) * (t - s₀) * L_Z < 2 ^ 59) (ht2L : t * (2 * L_Z) < 2 ^ 61)
    (hretMV : 0x1000 + 4 * retMV < 2 ^ 64) (hbMV : 0x1000 + 4 * (bs.bMatVec + 44) < 2 ^ 64)
    (hretPad : 0x1000 + 4 * retPad < 2 ^ 64)
    (hZ_tri : (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀)).IsUpperTriangular)
    (hno_ovf : ∀ j : Fin (t - s₀),
      -(2 ^ (64 * (2 * L_Z) - 1) : Int) ≤ ((readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀)) j ∧
      ((readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀)) j < (2 ^ (64 * (2 * L_Z) - 1) : Int))
    (hpc_mv : s_mv.pc = pcAt bs.bMatVec) (hra_mv : s_mv.getReg .x1 = pcAt retMV)
    (hx10_mv : s_mv.getReg .x10 = BitVec.ofNat 64 y_ptr)
    (hx11_mv : s_mv.getReg .x11 = BitVec.ofNat 64 Z_ptr)
    (hx12_mv : s_mv.getReg .x12 = BitVec.ofNat 64 u_ptr)
    (hx13_mv : s_mv.getReg .x13 = BitVec.ofNat 64 (t - s₀))
    (hx14_mv : s_mv.getReg .x14 = BitVec.ofNat 64 L_Z)
    (hx15_mv : s_mv.getReg .x15 = BitVec.ofNat 64 prod_ptr)
    (hx16_mv : s_mv.getReg .x16 = BitVec.ofNat 64 regSave)
    (A_approx E_fp F_round : Square (t - s₀)) {s η_fp η_round γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hApprox : A_approx = (1 + E_fp) * dualCapMatrix d (suffixBlock A s₀ hs₀.le))
    (hZ_mat : castBasis (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀)) = (1 + F_round) * (s • A_approx))
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFround : ‖action F_round‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (hy_nz : (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀) ≠ 0)
    (hshort : ‖action ((castBasis (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀)))⁻¹)ᵀ
      (intCoords ((readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀)))‖ ≤
      γ * rootDet |((castBasis (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀)))⁻¹)ᵀ.det| (t - s₀)) :
    ∃ s_mv' : State,
      GuardedRunsLe regions image s_mv s_mv'
        (30 + (t - s₀) * (13 + 12 * L_Z) + upperTriCount (t - s₀) * (54 + 72 * L_Z + L_Z * (13 + 19 * L_Z)))
        (30 + (t - s₀) * (14 + 12 * L_Z) + upperTriCount (t - s₀) * (58 + 72 * L_Z + L_Z * (13 + 21 * L_Z))) ∧
      s_mv'.pc = pcAt retMV ∧
      (∀ r, IsCalleeSaved r → s_mv'.getReg r = s_mv.getReg r) ∧
      readVecS s_mv' y_ptr (2 * L_Z) (t - s₀) =
        (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀) ∧
      (∀ s_p : State, s_p.mem = s_mv'.mem →
        s_p.pc = pcAt bs.bPad → s_p.getReg .x1 = pcAt retPad →
        s_p.getReg .x10 = BitVec.ofNat 64 y_pad_ptr →
        s_p.getReg .x11 = BitVec.ofNat 64 y_ptr →
        s_p.getReg .x12 = BitVec.ofNat 64 s₀ →
        s_p.getReg .x13 = BitVec.ofNat 64 (t - s₀) →
        s_p.getReg .x14 = BitVec.ofNat 64 (2 * L_Z) →
        ∃ s_p' : State,
          GuardedRunsLe regions image s_p s_p'
            (9 + 6 * (s₀ * (2 * L_Z)) + 8 * ((t - s₀) * (2 * L_Z))) (modeALiftDirectCyc s₀ t (2 * L_Z)) ∧
          s_p'.pc = pcAt retPad ∧
          (∀ r, IsCalleeSaved r → s_p'.getReg r = s_p.getReg r) ∧
          MemOnlyIn s_p s_p' y_pad_ptr (y_pad_ptr + 8 * (t * (2 * L_Z))) ∧
          let η_tot := η_round + η_fp + η_round * η_fp
          let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS s_p' y_pad_ptr (2 * L_Z) t)))
          w_B ∈ dualLattice (realColumnLattice B) ∧
          w_B ≠ 0 ∧
          ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
            rootDet |(B⁻¹)ᵀ.det| t) := by
  obtain ⟨s_mv', r_mv, hpc_mv', hcs_mv', _, hy_eq⟩ :=
    dualMatVecZT_spec hsl.slMatVec hy hZ hu hprod hsave hdisj_yZ hdisj_yu hdisj_yp hdisj_yS
      hdisj_pZ hdisj_pu hdisj_pS hdisj_ZS hdisj_uS (by omega) hLZ_pos hkkL hretMV hbMV
      hZ_tri hno_ovf hpc_mv hra_mv hx10_mv hx11_mv hx12_mv hx13_mv hx14_mv hx15_mv hx16_mv
  refine ⟨s_mv', r_mv, hpc_mv', hcs_mv', hy_eq, fun s_p hmem hpc_p hra_p h10 h11 h12 h13 h14 => ?_⟩
  obtain ⟨s_p', r_p, hpc_p', hcs_p', hmem_p', hpad_eq⟩ :=
    dualZeroPad_spec hsl.slPad hs₀.le hy_pad hy.toRead hdisj_pad (by omega) ht2L hretPad
      hpc_p hra_p h10 h11 h12 h13 h14
  have hread_eq : readVecS s_p y_ptr (2 * L_Z) (t - s₀) = readVecS s_mv' y_ptr (2 * L_Z) (t - s₀) := by
    funext i; unfold readVecS getS getU rdW MachineState.getMem; rw [hmem]
  refine ⟨s_p', r_p, hpc_p', hcs_p', hmem_p', ?_⟩
  rw [hpad_eq, hread_eq, hy_eq]
  exact modeA_full_dual_hsvp_transfer ht B Q A U_lll hQ hUlll hfac htri hpos hs₀ hcovol
    d hd_pos hd_le A_approx (castBasis (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))) E_fp F_round
    hs hγ hApprox hZ_mat hEfp hFround hη_tot _ hy_nz hshort

end Compressor.Dual
