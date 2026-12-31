import Submission.Compressor.Dual.SuffixCap
import Submission.Compressor.Dual.DualCap
import Submission.Compressor.Dual.MatrixPrep
import Submission.Compressor.Dual.ModeBWtu
import Submission.Compressor.Dual.ScaleIsqrt
import Submission.Compressor.Dual.Lift
import Submission.Compressor.Dual.LiftModeB
import Submission.Compressor.Primal.CompRound

/-!
# Project 2: Dual Basis Compression — Mode B (Dual-to-Primal, On-the-Fly `W * T = U`)

Provides the complete 100% relocatable RV64IM implementation and formal verification of
**Mode B (Dual-to-Primal)** basis compression and primal-to-dual lifting:
1. Relocatable code bundle `modeBCodeBundle` (1,414 RV64IM instructions) combining:
   - `dualSelectSuffixCode` (114 instrs): max-covolume suffix selector (`s₀ ∈ [0, t)`, `k = t - s₀`),
   - `dualCapClampCode` (28 instrs): optional Dual Diagonal Capping (`D_cap[i] = min(D_suf[i], τ²)`),
   - `dualReverseWCode` (32 instrs): builds reversed strictly upper `W_fp[i, j] = MU[s₀ + (k-1-j), s₀ + (k-1-i)]`,
   - `dualWtuSolveCode` (278 instrs): column-by-column on-the-fly size-reduced `W * T_hat = U`
     maintaining `|T_hat[i, j]| ≤ 1/2` and compact `int16_t` `U ∈ SL_k(ℤ)` (`|U[i, j]| ≤ ceil(k/4)+1`),
     ZERO `(3/2)^k` blowup!
   - `dualFindExtremumCode` (33 instrs, `findMin = 1`) + `dualScalePrepCode` (366 instrs, `modeB = 1`):
     reversed reciprocal diagonal scales `d_tilde[i] ≈ H * sqrt(D_min / D_cap[k - 1 - i])`,
   - `dualPrepULoCode` (63 instrs): High/Low rounding `T_hat → T_lo`,
   - `Compressor.Primal.compRoundTriCode` (365 instrs): shared division-free compensated triangular
     rounding kernel outputting compressed primal target `Z'`,
   - `dualLiftModeBCode` (114 instrs, zero divisions, 1-cycle `LH` on compact `int16_t` `U`) +
     `dualZeroPadCode` (21 instrs): exact `y = P (U z)` and `(0_{s₀}, y)` dual lift.
2. Exact algebraic Mode B bridge (`modeB_approx_factorization`) connecting
   `Compressor.Dual.modeB_exact_backward_perturbation`, `dualScalePrep_spec`, and
   `Compressor.Primal.compRoundTri_matrix_spec` directly to
   `Compressor.Dual.modeB_full_dual_hsvp_transfer`.
3. End-to-end verified RV64IM theorems:
   - `modeB_rv64_wtu_and_scale_spec`: chains `dualReverseWCode`, `dualWtuSolveCode` (with
     `modeB_exact_backward_perturbation` + single-exponential convolution bound!),
     `dualFindExtremumCode` (`findMin = 1`), `dualScalePrepCode` (`modeB = 1`), and `dualPrepULoCode`,
   - `modeB_rv64_full_dual_hsvp_transfer`: chains shared `compRoundTriCode` + `dualLiftModeBCode`
     + `dualZeroPadCode` + `modeB_exact_backward_perturbation` +
     `Compressor.Dual.modeB_full_dual_hsvp_transfer`!
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Matrix

-- =====================================================================
-- Section 1: Relocatable Mode B Code Bundle (1,414 instrs) & Slice Map
-- =====================================================================

theorem dualLiftModeBCode_length : dualLiftModeBCode.length = 114 := rfl

/-- Offsets of the 10 relocatable Mode B kernels inside `modeBCodeBundle`. -/
def modeBOffSel    : Nat := 0
def modeBOffCap    : Nat := 114
def modeBOffRevW   : Nat := 142
def modeBOffWtu    : Nat := 174
def modeBOffExt    : Nat := 452
def modeBOffScale  : Nat := 485
def modeBOffPrepLo : Nat := 851
def modeBOffCR     : Nat := 914
def modeBOffLift   : Nat := 1279
def modeBOffPad    : Nat := 1393

/-- Contiguous 100%-relocatable RV64IM code bundle for **Mode B (Dual-to-Primal)** (1,414 instrs).
Combines on-the-fly size-reduced `W * T_hat = U`, compact `int16_t` `U`, shared
`Compressor.Primal.compRoundTriCode`, and exact division-free `y = P (U z)` lifting. -/
def modeBCodeBundle : List Instruction :=
  dualSelectSuffixCode ++ dualCapClampCode ++ dualReverseWCode ++ dualWtuSolveCode ++
  dualFindExtremumCode ++ dualScalePrepCode ++ dualPrepULoCode ++
  Compressor.Primal.compRoundTriCode ++ dualLiftModeBCode ++ dualZeroPadCode

private theorem dualSelectSuffixCode_len' : dualSelectSuffixCode.length = 114 := rfl
private theorem dualCapClampCode_len' : dualCapClampCode.length = 28 := rfl
private theorem dualZeroPadCode_len' : dualZeroPadCode.length = 21 := rfl

theorem modeBCodeBundle_length : modeBCodeBundle.length = 1414 := by
  simp only [modeBCodeBundle, List.length_append, dualSelectSuffixCode_len',
    dualCapClampCode_len', dualReverseWCode_length, dualWtuSolveCode_length,
    dualFindExtremumCode_length, dualScalePrepCode_length, dualPrepULoCode_length,
    Compressor.Primal.compRoundTriCode_length, dualLiftModeBCode_length,
    dualZeroPadCode_len']

theorem modeBCodeBundle_encodable : modeBCodeBundle.all isEncodable = true := by
  unfold modeBCodeBundle
  simp only [List.all_append, dualSelectSuffixCode_encodable, dualCapClampCode_encodable,
    dualReverseWCode_encodable, dualWtuSolveCode_encodable, dualFindExtremumCode_encodable,
    dualScalePrepCode_encodable, dualPrepULoCode_encodable,
    Compressor.Primal.compRoundTriCode_encodable, dualLiftModeBCode_encodable,
    dualZeroPadCode_encodable, Bool.and_self]

/-- Relocatable base offsets for the 10 Mode B kernels. -/
structure ModeBBases where
  bSel    : Nat
  bCap    : Nat
  bRevW   : Nat
  bWtu    : Nat
  bExt    : Nat
  bScale  : Nat
  bPrepLo : Nat
  bCR     : Nat
  bLift   : Nat
  bPad    : Nat
  deriving DecidableEq, Repr

/-- Standard contiguous Mode B placement starting at arbitrary instruction index `base`. -/
def ModeBBases.fromBundle (base : Nat) : ModeBBases :=
  { bSel := base + modeBOffSel, bCap := base + modeBOffCap, bRevW := base + modeBOffRevW
    bWtu := base + modeBOffWtu, bExt := base + modeBOffExt, bScale := base + modeBOffScale
    bPrepLo := base + modeBOffPrepLo, bCR := base + modeBOffCR, bLift := base + modeBOffLift
    bPad := base + modeBOffPad }

/-- Relocatable `SliceAt` witnesses for all 10 Mode B kernels in an abstract `image`. -/
structure ModeBSlices (image : Image) (bs : ModeBBases) : Prop where
  slSel    : SliceAt image bs.bSel dualSelectSuffixCode
  slCap    : SliceAt image bs.bCap dualCapClampCode
  slRevW   : SliceAt image bs.bRevW dualReverseWCode
  slWtu    : SliceAt image bs.bWtu dualWtuSolveCode
  slExt    : SliceAt image bs.bExt dualFindExtremumCode
  slScale  : SliceAt image bs.bScale dualScalePrepCode
  slPrepLo : SliceAt image bs.bPrepLo dualPrepULoCode
  slCR     : SliceAt image bs.bCR Compressor.Primal.compRoundTriCode
  slLift   : SliceAt image bs.bLift dualLiftModeBCode
  slPad    : SliceAt image bs.bPad dualZeroPadCode

/-- Extract all 10 relocatable Mode B slices from a single `SliceAt image base modeBCodeBundle`. -/
theorem ModeBSlices.ofBundle {image : Image} {base : Nat}
    (h : SliceAt image base modeBCodeBundle) :
    ModeBSlices image (ModeBBases.fromBundle base) := by
  have h1 : SliceAt image base (dualSelectSuffixCode ++ (dualCapClampCode ++
      (dualReverseWCode ++ (dualWtuSolveCode ++ (dualFindExtremumCode ++
      (dualScalePrepCode ++ (dualPrepULoCode ++ (Compressor.Primal.compRoundTriCode ++
      (dualLiftModeBCode ++ dualZeroPadCode))))))))) := by
    unfold modeBCodeBundle at h; simp only [List.append_assoc] at h; exact h
  have s0 := h1.left
  have r1 := h1.right; rw [dualSelectSuffixCode_len'] at r1
  have s1 := r1.left
  have r2 := r1.right; rw [dualCapClampCode_len', Nat.add_assoc] at r2
  have s2 := r2.left
  have r3 := r2.right; rw [dualReverseWCode_length, Nat.add_assoc] at r3
  have s3 := r3.left
  have r4 := r3.right; rw [dualWtuSolveCode_length, Nat.add_assoc] at r4
  have s4 := r4.left
  have r5 := r4.right; rw [dualFindExtremumCode_length, Nat.add_assoc] at r5
  have s5 := r5.left
  have r6 := r5.right; rw [dualScalePrepCode_length, Nat.add_assoc] at r6
  have s6 := r6.left
  have r7 := r6.right; rw [dualPrepULoCode_length, Nat.add_assoc] at r7
  have s7 := r7.left
  have r8 := r7.right; rw [Compressor.Primal.compRoundTriCode_length, Nat.add_assoc] at r8
  have s8 := r8.left
  have r9 := r8.right; rw [dualLiftModeBCode_length, Nat.add_assoc] at r9
  exact ⟨by simpa only [ModeBBases.fromBundle, modeBOffSel, Nat.add_zero] using s0,
    s1, s2, s3, s4, s5, s6, s7, s8, r9⟩

-- =====================================================================
-- Section 2: Mode B Cycle & Scratch-Space Formulas
-- =====================================================================

/-- Exact proven RV64IM cycle upper bound for full Mode B compression
(suffix selection + optional capping + reverse W + `W * T_hat = U` + extremum +
reversed reciprocal scale prep + `T_lo` rounding + shared `CompRound`). -/
def modeBCompressCyc (t k : Nat) (wc : WtuCfg) (sc : ScaleCfg)
    (cr : Compressor.Primal.CompRoundCfg) : Nat :=
  (40 + t * (716 + 7 * sc.L_D)) +
  (5 + k * (17 + 18 * sc.L_D)) +
  reverseWCyc k wc.L_inv +
  wtuTotalCyc wc +
  findExtremumCyc k sc.L_D +
  scaleTotalCyc sc +
  prepULoCyc k cr.L_mu_lo +
  Compressor.Primal.compRoundTotalCyc cr

/-- Exact proven RV64IM cycle upper bound for Mode B exact dual lift `y = P (U z)` + zero-pad. -/
def modeBLiftCyc (s₀ t L_y : Nat) : Nat :=
  let k := t - s₀
  (30 + k * (23 + 8 * L_y) + colUpperCount k * (25 + 19 * L_y)) +
  (11 + 6 * (s₀ * L_y) + 8 * (k * L_y))

/-- Total working buffer footprint (in bytes) of Mode B compression stages
(incl. compact `int16_t` `U` table `8 * halfWordsFor (colUpperCount k)` bytes!). -/
def modeBWorkBytes (t : Nat) (wc : WtuCfg) (sc : ScaleCfg)
    (cr : Compressor.Primal.CompRoundCfg) : Nat :=
  8 * (t + 8 + halfWordsFor (colUpperCount wc.k) +
       sc.k * sc.L_u0 + wc.k * wc.k * (2 * wc.L_inv) +
       cr.k * cr.k * (cr.L_mu_lo + cr.L_Z) +
       max wc.scratchWords (max sc.scratchWords cr.scratchWords))

-- =====================================================================
-- Section 3: Exact Algebraic Bridge (`modeB_exact_backward_perturbation` → `modeB_full_dual_hsvp_transfer`)
-- =====================================================================

/-- **Exact Algebraic Mode B Fixed-Point & Compensated-Rounding Factorization:**
Combines:
- Backward perturbation identity from `dualWtuSolve_matrix_spec` / `modeB_exact_backward_perturbation`:
  `reversedDual A_cap * castBasis U = (1 - G_inv) * (diag(r_rev⁻¹) * T_hat)` with `(1 - G_inv).det = 1`,
- Positive reversed reciprocal diagonal scales `d_real` (`δ i = d_real i / (s * (r_rev i)⁻¹) - 1`),
- Compensated rounding output `castBasis Z' = (1 + F_round) * (diag(d_real) * T_hat) + E_acc`,

defining `D'_hat := s⁻¹ • (diag(d_real) * T_hat)`,
`E_fp := (1 + diag(δ)) * (1 - G_inv)⁻¹ - 1`, and
`F_eff := F_round + E_acc * (s • D'_hat)⁻¹`, proving the exact identities:
1. `D'_hat = (1 + E_fp) * (reversedDual A_cap * castBasis U)`,
2. `(s • D'_hat).det ≠ 0`,
3. `castBasis Z' = (1 + F_eff) * (s • D'_hat)`,
4. `F_eff.IsUpperTriangular` whenever `F_round` and `E_acc` are upper-triangular. -/
theorem modeB_approx_factorization {k : ℕ}
    (A_cap T_hat G_inv F_round E_acc : Square k) (U Z' : IntMat k)
    (r_rev d_real : Fin k → ℝ) {s : ℝ}
    (hs : 0 < s) (hr_pos : ∀ i, 0 < r_rev i) (hd_pos : ∀ i, 0 < d_real i)
    (hTtri : T_hat.IsUpperTriangular) (hTdiag : ∀ i, T_hat i i = 1)
    (hGdet : (1 - G_inv).det = 1)
    (hback : reversedDual A_cap * castBasis U =
      (1 - G_inv) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat))
    (hZ'_dec : castBasis Z' = (1 + F_round) * (Matrix.diagonal d_real * T_hat) + E_acc) :
    let δ : Fin k → ℝ := fun i => d_real i / (s * (r_rev i)⁻¹) - 1
    let D'_hat : Square k := s⁻¹ • (Matrix.diagonal d_real * T_hat)
    let E_fp : Square k := (1 + Matrix.diagonal δ) * (1 - G_inv)⁻¹ - 1
    let F_eff : Square k := F_round + E_acc * (s • D'_hat)⁻¹
    D'_hat = (1 + E_fp) * (reversedDual A_cap * castBasis U) ∧
    (s • D'_hat).det ≠ 0 ∧
    castBasis Z' = (1 + F_eff) * (s • D'_hat) ∧
    (F_round.IsUpperTriangular → E_acc.IsUpperTriangular → F_eff.IsUpperTriangular) := by
  intro δ D'_hat E_fp F_eff
  have hunitG : IsUnit (1 - G_inv).det := by rw [hGdet]; exact isUnit_one
  have hdiag_δ : (1 + Matrix.diagonal δ) * Matrix.diagonal (fun i => (r_rev i)⁻¹) =
      s⁻¹ • Matrix.diagonal d_real := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, δ]
      have hri : r_rev i ≠ 0 := (hr_pos i).ne'
      field_simp [hs.ne', hri]; ring
    · simp only [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_ne _ h, Matrix.smul_apply, smul_eq_mul, add_zero, mul_zero]
  have hDhat : D'_hat = (1 + E_fp) * (reversedDual A_cap * castBasis U) := by
    have h1E : 1 + E_fp = (1 + Matrix.diagonal δ) * (1 - G_inv)⁻¹ := by
      dsimp only [E_fp]; exact add_sub_cancel 1 _
    rw [h1E, hback]
    calc D'_hat
        = (s⁻¹ • Matrix.diagonal d_real) * T_hat := by dsimp only [D'_hat]; rw [Matrix.smul_mul]
      _ = ((1 + Matrix.diagonal δ) * Matrix.diagonal (fun i => (r_rev i)⁻¹)) * T_hat := by
            rw [hdiag_δ]
      _ = (1 + Matrix.diagonal δ) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat) :=
            Matrix.mul_assoc _ _ _
      _ = (1 + Matrix.diagonal δ) *
            (((1 - G_inv)⁻¹ * (1 - G_inv)) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat)) := by
            rw [Matrix.nonsing_inv_mul _ hunitG, Matrix.one_mul]
      _ = ((1 + Matrix.diagonal δ) * (1 - G_inv)⁻¹) *
            ((1 - G_inv) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat)) := by
            simp only [Matrix.mul_assoc]
  have hsD_eq : s • D'_hat = Matrix.diagonal d_real * T_hat := by
    dsimp only [D'_hat]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hsD_tri : (s • D'_hat).IsUpperTriangular := by
    rw [hsD_eq]
    intro i j hij
    rw [Matrix.diagonal_mul, hTtri hij, mul_zero]
  have hsD_diag : ∀ i, (s • D'_hat) i i ≠ 0 := fun i => by
    rw [hsD_eq, Matrix.diagonal_mul, hTdiag i, mul_one]; exact (hd_pos i).ne'
  have hsD_det : (s • D'_hat).det ≠ 0 := hsD_tri.det_ne_zero_iff.mpr hsD_diag
  have hZ'_eq : castBasis Z' = (1 + F_eff) * (s • D'_hat) := by
    dsimp only [F_eff]
    rw [← add_assoc, add_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsD_det), Matrix.mul_one, hsD_eq]
    exact hZ'_dec
  refine ⟨hDhat, hsD_det, hZ'_eq, fun hFtri hEtri => ?_⟩
  have hinv_tri : ((s • D'_hat)⁻¹).IsUpperTriangular :=
    (inv_isUpperTriangular_and_diag _ hsD_tri hsD_diag).1
  intro i j hij
  dsimp only [F_eff]
  rw [Matrix.add_apply, hFtri hij, zero_add, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hri : r < i
  · rw [hEtri hri, zero_mul]
  · rw [hinv_tri (lt_of_lt_of_le hij (not_lt.mp hri)), mul_zero]

-- =====================================================================
-- Section 4: End-to-End Mode B RV64IM Execution & Dual-to-Primal HSVP Transfer
-- =====================================================================

/-- **Mode B Pre-Rounding RV64IM Stage Pack (`W * T_hat = U` + Reversed Reciprocal Scaling):**
Chains our verified relocatable Mode B RV64IM kernels:
1. `dualReverseWCode` → builds `W_fp[i, j] = MU[s₀ + (k-1-j), s₀ + (k-1-i)]`,
2. `dualWtuSolveCode` (`dualWtuSolve_matrix_spec`) → produces size-reduced `T_hat` (`|T_hat_ij| ≤ 1/2`),
   compact `int16_t` `U ∈ SL_k(ℤ)` (`U.det = 1`), and exact backward perturbation
   `reversedDual A_cap * castBasis U = (1 - G_inv) * (diag(r_rev⁻¹) * T_hat)` with single-exponential
   convolution bound on `M_rev⁻¹ * R * T_hat⁻¹`,
3. `dualFindExtremumCode` (`findMin = 1`) → finds `D_min` index & pointer,
4. `dualScalePrepCode` (`modeB = 1`) → computes reversed reciprocal fixed-point scales
   `d_tilde[i] ≈ H * sqrt(D_min / D_cap[k - 1 - i])` with exact relative error bound,
5. `dualPrepULoCode` → High/Low split `T_lo[i, j] = roundShiftWords(T_hat[i, j], sh)`. -/
theorem modeB_rv64_wtu_and_scale_spec {regions : MemoryRegions} {image : Image}
    {bs : ModeBBases} (hsl : ModeBSlices image bs)
    {t s₀ : Nat} (hs₀ : s₀ < t) (ht : t ≤ 2 ^ 16)
    {wc : WtuCfg} {wm : WtuMem} {sc : ScaleCfg} {sm : ScaleMem} {pdesc : PrepULoDesc}
    (hmodeB : sc.modeB = 1)
    (hwc_v : wc.Valid) (hwm_ok : wm.Ok regions image wc)
    (hsc_v : sc.Valid) (hsm_ok : sm.Ok regions image sc) (hp_ok : pdesc.Ok regions image)
    {mu_src : Nat}
    (hW_w : BufOk regions image wm.W_ptr ((t - s₀) * (t - s₀) * wc.L_inv) true)
    (hmu_buf : BufOk regions image mu_src (t * t * wc.L_inv) false)
    (hdisj_W_mu : wm.W_ptr + 8 * ((t - s₀) * (t - s₀) * wc.L_inv) ≤ mu_src ∨
      mu_src + 8 * (t * t * wc.L_inv) ≤ wm.W_ptr)
    (hb_wtu : 0x1000 + 4 * (bs.bWtu + dualWtuSolveCode.length) < 2 ^ 64)
    (hb_sc : 0x1000 + 4 * (bs.bScale + dualScalePrepCode.length) < 2 ^ 64)
    (hb_p : 0x1000 + 4 * (bs.bPrepLo + dualPrepULoCode.length) < 2 ^ 64)
    {s_rw s_wtu s_ext s_sc s_pl : State} {retRW retWtu retExt retSc retPL : Nat}
    (hretRW : 0x1000 + 4 * retRW < 2 ^ 64) (hretWtu : 0x1000 + 4 * retWtu < 2 ^ 64)
    (hretExt : 0x1000 + 4 * retExt < 2 ^ 64) (hretSc : 0x1000 + 4 * retSc < 2 ^ 64)
    (hretPL : 0x1000 + 4 * retPL < 2 ^ 64)
    -- Stage 3: reverseW inputs
    (hpc_rw : s_rw.pc = pcAt bs.bRevW) (hra_rw : s_rw.getReg .x1 = pcAt retRW)
    (hx10_rw : s_rw.getReg .x10 = BitVec.ofNat 64 wm.W_ptr)
    (hx11_rw : s_rw.getReg .x11 = BitVec.ofNat 64 mu_src)
    (hx12_rw : s_rw.getReg .x12 = BitVec.ofNat 64 t)
    (hx13_rw : s_rw.getReg .x13 = BitVec.ofNat 64 s₀)
    (hx14_rw : s_rw.getReg .x14 = BitVec.ofNat 64 wc.L_inv)
    -- Stage 4: dualWtuSolve inputs & exact matrix model
    (hwm_desc : wm.DescMatches wc s_wtu)
    (hpc_wtu : s_wtu.pc = pcAt bs.bWtu) (hra_wtu : s_wtu.getReg .x1 = pcAt retWtu)
    (hx10_wtu : s_wtu.getReg .x10 = BitVec.ofNat 64 wm.desc_ptr)
    (hW_bnd : ∀ r col, r < col → col < wc.k →
      -(2 ^ (64 * wc.w_inv - 1) : Int) ≤ getS s_wtu (wm.wEntry wc r col) wc.L_inv ∧
      getS s_wtu (wm.wEntry wc r col) wc.L_inv ≤ (2 ^ (64 * wc.w_inv - 1) : Int))
    (A_cap M_rev : Square wc.k) (r_rev : Fin wc.k → ℝ)
    (hr : ∀ i, r_rev i ≠ 0) (hMtri : M_rev.IsUpperTriangular) (hMdiag : ∀ i, M_rev i i = 1)
    (hMsize : ∀ i j : Fin wc.k, i < j → |M_rev i j| ≤ 1 / 2)
    (hB : reversedTranspose A_cap = M_rev * Matrix.diagonal r_rev)
    {ε_μ : ℝ} (hε : 0 ≤ ε_μ)
    (hW_err : ∀ i j : Fin wc.k, i < j →
      |M_rev i j - (getS s_wtu (wm.wEntry wc i.val j.val) wc.L_inv : ℝ) / ((2 : ℝ) ^ (64 * wc.w_inv))| ≤ ε_μ)
    -- Stage 5a: findExtremum (findMin = 1) inputs
    (hpc_ext : s_ext.pc = pcAt bs.bExt) (hra_ext : s_ext.getReg .x1 = pcAt retExt)
    (hx10_ext : s_ext.getReg .x10 = BitVec.ofNat 64 sm.D_ptr)
    (hx11_ext : s_ext.getReg .x11 = BitVec.ofNat 64 sc.k)
    (hx12_ext : s_ext.getReg .x12 = BitVec.ofNat 64 sc.L_D)
    (hx13_ext : s_ext.getReg .x13 = BitVec.ofNat 64 1)
    -- Stage 5b: scalePrep (modeB = 1) inputs
    (hsm_desc : sm.DescMatches sc s_sc)
    (hpc_sc : s_sc.pc = pcAt bs.bScale) (hra_sc : s_sc.getReg .x1 = pcAt retSc)
    (hx10_sc : s_sc.getReg .x10 = BitVec.ofNat 64 sm.desc_ptr)
    (hH_pos : 0 < getU s_sc sm.H_ptr sc.L_Z) (hH_lt : getU s_sc sm.H_ptr sc.L_Z < 2 ^ (64 * sc.L_Z - 1))
    (hD_pos : ∀ i < sc.k, 0 < getU s_sc (sm.dEntry sc i) sc.L_D)
    (hdref_pos : 0 < getU s_sc sm.d_ref_ptr sc.L_D)
    (hmin_le_D : ∀ i < sc.k, getU s_sc sm.d_ref_ptr sc.L_D ≤ getU s_sc (sm.dEntry sc (sc.k - 1 - i)) sc.L_D)
    -- Stage 6: prepULo inputs
    (hp_desc : pdesc.Matches s_pl)
    (hpc_pl : s_pl.pc = pcAt bs.bPrepLo) (hra_pl : s_pl.getReg .x1 = pcAt retPL)
    (hx10_pl : s_pl.getReg .x10 = BitVec.ofNat 64 pdesc.desc_ptr)
    (hp_fit : ∀ i < pdesc.k, ∀ j < pdesc.k, i < j →
      -(2 ^ (64 * pdesc.L_lo - 1) : Int) ≤ Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh ∧
      Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh < (2 ^ (64 * pdesc.L_lo - 1) : Int)) :
    (∃ s_rw' : State,
      GuardedRunsLe regions image s_rw s_rw' (reverseWCyc (t - s₀) wc.L_inv) (reverseWCyc (t - s₀) wc.L_inv) ∧
      s_rw'.pc = pcAt retRW ∧ (∀ r, IsCalleeSaved r → s_rw'.getReg r = s_rw.getReg r) ∧
      MemOnlyIn s_rw s_rw' wm.W_ptr (wm.W_ptr + 8 * ((t - s₀) * (t - s₀) * wc.L_inv)) ∧
      (∀ i < t - s₀, ∀ j < t - s₀, i < j →
        getS s_rw' (wm.W_ptr + 8 * ((i * (t - s₀) + j) * wc.L_inv)) wc.L_inv =
        getS s_rw (mu_src + 8 * (((s₀ + ((t - s₀) - 1 - j)) * t + (s₀ + ((t - s₀) - 1 - i))) * wc.L_inv)) wc.L_inv)) ∧
    (∃ s_wtu' : State,
      GuardedRunsLe regions image s_wtu s_wtu' (wtuTotalCyc wc) (wtuTotalCyc wc) ∧
      s_wtu'.pc = pcAt retWtu ∧ (∀ r, IsCalleeSaved r → s_wtu'.getReg r = s_wtu.getReg r) ∧
      MemExcept s_wtu s_wtu' (wm.ModRange wc) ∧
      let scale : ℝ := (2 : ℝ) ^ (64 * wc.w_inv)
      let T_hat : Square wc.k := Matrix.of fun i j =>
        if i.val ≤ j.val then (getS s_wtu' (wm.tEntry wc i.val j.val) wc.L_inv : ℝ) / scale else 0
      let U : IntMat wc.k := readUnitUpperH16Mat s_wtu' wm.U_ptr wc.k
      let R : Square wc.k := M_rev * T_hat - castBasis U
      let G_inv : Square wc.k := Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * T_hat⁻¹) * Matrix.diagonal r_rev
      T_hat.IsUpperTriangular ∧ (∀ i, T_hat i i = 1) ∧
      (∀ i j : Fin wc.k, i < j → |T_hat i j| ≤ 1 / 2) ∧
      U.det = 1 ∧
      reversedDual A_cap * castBasis U = (1 - G_inv) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat) ∧
      (∀ a b : Fin wc.k, b ≤ a → G_inv a b = 0) ∧ (1 - G_inv).det = 1) ∧
    (∃ (s_ext' : State) (best : Nat),
      GuardedRunsLe regions image s_ext s_ext' (findExtremumCyc sc.k sc.L_D) (findExtremumCyc sc.k sc.L_D) ∧
      s_ext'.pc = pcAt retExt ∧ s_ext'.mem = s_ext.mem ∧
      (∀ r, IsCalleeSaved r → s_ext'.getReg r = s_ext.getReg r) ∧
      best < sc.k ∧ s_ext'.getReg .x10 = BitVec.ofNat 64 best ∧
      s_ext'.getReg .x11 = BitVec.ofNat 64 (sm.D_ptr + 8 * sc.L_D * best) ∧
      (∀ i < sc.k, getU s_ext (sm.D_ptr + 8 * sc.L_D * best) sc.L_D ≤ getU s_ext (sm.D_ptr + 8 * sc.L_D * i) sc.L_D)) ∧
    (∃ s_sc' : State,
      GuardedRunsLe regions image s_sc s_sc' (scaleTotalCyc sc) (scaleTotalCyc sc) ∧
      s_sc'.pc = pcAt retSc ∧ (∀ r, IsCalleeSaved r → s_sc'.getReg r = s_sc.getReg r) ∧
      MemExcept s_sc s_sc' (sm.ModRange sc) ∧
      (∀ i < sc.k,
        let d_real : ℝ := (getS s_sc' (sm.outEntry sc i) sc.L_u0 : ℝ) / (2 : ℝ) ^ (64 * sc.L_res)
        let d_ideal : ℝ := (getU s_sc sm.H_ptr sc.L_Z : ℝ) *
          Real.sqrt ((getU s_sc sm.d_ref_ptr sc.L_D : ℝ) / (getU s_sc (sm.dEntry sc (sc.k - 1 - i)) sc.L_D : ℝ))
        d_real ≤ d_ideal ∧
        |d_real / d_ideal - 1| ≤
          Real.sqrt ((getU s_sc (sm.dEntry sc (sc.k - 1 - i)) sc.L_D : ℝ) / (getU s_sc sm.d_ref_ptr sc.L_D : ℝ)) /
            (2 : ℝ) ^ (64 * sc.w_sqrt))) ∧
    (∃ s_pl' : State,
      GuardedRunsLe regions image s_pl s_pl' (prepULoCyc pdesc.k pdesc.L_lo) (prepULoCyc pdesc.k pdesc.L_lo) ∧
      s_pl'.pc = pcAt retPL ∧ (∀ r, IsCalleeSaved r → s_pl'.getReg r = s_pl.getReg r) ∧
      MemExcept s_pl s_pl' pdesc.ModRange ∧
      (∀ i < pdesc.k, ∀ j < pdesc.k, i < j →
        getS s_pl' (pdesc.u_lo_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_lo)) pdesc.L_lo =
        Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh)) := by
  have hRW := dualReverseW_spec hsl.slRevW hW_w hmu_buf hdisj_W_mu hs₀ ht hwc_v.L_inv_pos
    (by have := hwc_v.hw_bound; unfold WtuCfg.L_inv; omega) hretRW hpc_rw hra_rw
    hx10_rw hx11_rw hx12_rw hx13_rw hx14_rw
  have hWtu := dualWtuSolve_matrix_spec hsl.slWtu hwc_v hwm_ok hwm_desc hb_wtu hretWtu
    hpc_wtu hra_wtu hx10_wtu hW_bnd A_cap M_rev r_rev hr hMtri hMdiag hMsize hB hε hW_err
  have hExt := dualFindExtremum_spec hsl.slExt hsm_ok.hD (by have := hsc_v.hk_pos; omega)
    (by have := hsc_v.hk_bound; omega) (by have := hsc_v.hLD_pos; omega) (by have := hsc_v.hLD_b; omega)
    (Or.inr rfl) hretExt hpc_ext hra_ext hx10_ext hx11_ext hx12_ext hx13_ext
  have hSc := dualScalePrep_spec hsl.slScale hsc_v hsm_ok hsm_desc hb_sc hretSc hpc_sc hra_sc hx10_sc
    hH_pos hH_lt hD_pos hdref_pos (fun i hi => ⟨fun h0 => by omega, fun _ => hmin_le_D i hi⟩)
  have hPL := dualPrepULo_spec hsl.slPrepLo hp_ok hp_desc hb_p hretPL hpc_pl hra_pl hx10_pl hp_fit
  refine ⟨hRW, ?_, ?_, ?_, hPL⟩
  · obtain ⟨sf, r, hpc, hcs, hmod, h1, h2, h3, h4, h5, h6, h7, _⟩ := hWtu
    exact ⟨sf, r, hpc, hcs, hmod, h1, h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨sf, best, r, hpc, hmem, hcs, hblt, h10, h11, _, hmin⟩ := hExt
    exact ⟨sf, best, r, hpc, hmem, hcs, hblt, h10, h11, hmin rfl⟩
  · obtain ⟨sf, r, hpc, hcs, hmod, _, herr⟩ := hSc
    refine ⟨sf, r, hpc, hcs, hmod, fun i hi => ?_⟩
    have hi_e := herr i hi
    simp only [hmodeB, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hi_e
    exact hi_e

/-- **End-to-End RV64IM Mode B Compression + Exact `y = P (U z)` Dual-to-Primal HSVP Transfer:**
Chains:
1. Shared RV64IM `Compressor.Primal.compRoundTriCode` on `(d_tilde, T_hat, T_lo)` → compressed
   primal target `Z'`,
2. RV64IM `dualLiftModeBCode` (reading compact `int16_t` `U ∈ SL_k(ℤ)` via 1-cycle `LH`, ZERO divisions!)
   → `y = revVec (U *ᵥ z)` in memory,
3. RV64IM `dualZeroPadCode` → `y_pad = (0_{s₀}, y)` in memory,
4. `modeB_approx_factorization` + **`Compressor.Dual.modeB_full_dual_hsvp_transfer`**,
proving that ANY primal HSVP solution `z ≠ 0` for `Z'` lifts via RV64IM to
`w_B ∈ dualLattice (realColumnLattice B) \ {0}` with
`‖w_B‖ ≤ ((1 + η_tot)/(1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ * rootDet |(B⁻¹)ᵀ.det| t`! -/
theorem modeB_rv64_full_dual_hsvp_transfer {regions : MemoryRegions} {image : Image}
    {bs : ModeBBases} (hsl : ModeBSlices image bs)
    {t s₀ : Nat} (ht : 0 < t) (hs₀ : s₀ < t)
    (B Q A : Square t) (U_lll : IntMat t)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    -- Backward perturbation output of `dualWtuSolveCode` (`modeB_exact_backward_perturbation`)
    (T_hat G_inv : Square (t - s₀)) (r_rev : Fin (t - s₀) → ℝ)
    (hr_pos : ∀ i, 0 < r_rev i)
    (hTtri : T_hat.IsUpperTriangular) (hTdiag : ∀ i, T_hat i i = 1)
    (hGdet : (1 - G_inv).det = 1)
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
    (hT_hi_eq : ∀ i j : Fin cr.k, i < j →
      T_hat ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        (getS s_cr (cm.uHiEntry cr i.val j.val) cr.L_mu_hi : ℝ) / (2 : ℝ) ^ (64 * cr.w_hi))
    -- RV64IM `dualLiftModeBCode` + `dualZeroPadCode` setup on compact `int16_t` `U` and primal `z`
    {y_ptr U_ptr z_ptr L_y regSave y_pad_ptr retLift retPad : Nat} {s_lift : State}
    (hy : BufOk regions image y_ptr ((t - s₀) * L_y) true)
    (hU : HalfBufOk regions image U_ptr (colUpperCount (t - s₀)) false)
    (hz : BufOk regions image z_ptr ((t - s₀) * L_y) false)
    (hsave : BufOk regions image regSave 9 true)
    (hy_pad : BufOk regions image y_pad_ptr (t * L_y) true)
    (hdisj_yz : y_ptr + 8 * ((t - s₀) * L_y) ≤ z_ptr ∨ z_ptr + 8 * ((t - s₀) * L_y) ≤ y_ptr)
    (hdisj_yU : y_ptr + 8 * ((t - s₀) * L_y) ≤ U_ptr ∨ U_ptr + 8 * halfWordsFor (colUpperCount (t - s₀)) ≤ y_ptr)
    (hdisj_yS : y_ptr + 8 * ((t - s₀) * L_y) ≤ regSave ∨ regSave + 72 ≤ y_ptr)
    (hdisj_zS : z_ptr + 8 * ((t - s₀) * L_y) ≤ regSave ∨ regSave + 72 ≤ z_ptr)
    (hdisj_US : U_ptr + 8 * halfWordsFor (colUpperCount (t - s₀)) ≤ regSave ∨ regSave + 72 ≤ U_ptr)
    (hdisj_pad : y_pad_ptr + 8 * (t * L_y) ≤ y_ptr ∨ y_ptr + 8 * ((t - s₀) * L_y) ≤ y_pad_ptr)
    (hLy_pos : 0 < L_y) (htLy : t * L_y < 2 ^ 61)
    (hretLift : 0x1000 + 4 * retLift < 2 ^ 64) (hbLift : 0x1000 + 4 * (bs.bLift + 50) < 2 ^ 64)
    (hretPad : 0x1000 + 4 * retPad < 2 ^ 64)
    (hback : reversedDual (dualCapMatrix d (suffixBlock A s₀ hs₀.le)) *
      castBasis (readUnitUpperH16Mat s_lift U_ptr (t - s₀)) =
      (1 - G_inv) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat))
    (hno_ovf : ∀ r : Fin (t - s₀),
      -(2 ^ (64 * L_y - 1) : Int) ≤
        ((readUnitUpperH16Mat s_lift U_ptr (t - s₀)) *ᵥ readVecS s_lift z_ptr L_y (t - s₀)) r ∧
      ((readUnitUpperH16Mat s_lift U_ptr (t - s₀)) *ᵥ readVecS s_lift z_ptr L_y (t - s₀)) r <
        (2 ^ (64 * L_y - 1) : Int))
    (hpc_lift : s_lift.pc = pcAt bs.bLift) (hra_lift : s_lift.getReg .x1 = pcAt retLift)
    (hx10_lift : s_lift.getReg .x10 = BitVec.ofNat 64 y_ptr)
    (hx11_lift : s_lift.getReg .x11 = BitVec.ofNat 64 U_ptr)
    (hx12_lift : s_lift.getReg .x12 = BitVec.ofNat 64 z_ptr)
    (hx13_lift : s_lift.getReg .x13 = BitVec.ofNat 64 (t - s₀))
    (hx14_lift : s_lift.getReg .x14 = BitVec.ofNat 64 L_y)
    (hx15_lift : s_lift.getReg .x15 = BitVec.ofNat 64 regSave)
    (hz_nz : readVecS s_lift z_ptr L_y (t - s₀) ≠ 0)
    -- Perturbation parameters
    {s η_fp η_round γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1) :
    ∃ (s_cr' s_lift' : State),
      GuardedRunsLe regions image s_cr s_cr'
        (Compressor.Primal.compRoundTotalCyc cr) (Compressor.Primal.compRoundTotalCyc cr) ∧
      s_cr'.pc = pcAt retCR ∧
      (∀ r, IsCalleeSaved r → s_cr'.getReg r = s_cr.getReg r) ∧
      MemExcept s_cr s_cr' (cm.ModRange cr) ∧
      GuardedRunsLe regions image s_lift s_lift'
        (30 + (t - s₀) * (21 + 8 * L_y) + colUpperCount (t - s₀) * (22 + 17 * L_y))
        (30 + (t - s₀) * (23 + 8 * L_y) + colUpperCount (t - s₀) * (25 + 19 * L_y)) ∧
      s_lift'.pc = pcAt retLift ∧
      (∀ r, IsCalleeSaved r → s_lift'.getReg r = s_lift.getReg r) ∧
      MemOnlyInPair s_lift s_lift' y_ptr (y_ptr + 8 * ((t - s₀) * L_y)) regSave (regSave + 72) ∧
      let Z' : IntMat (t - s₀) := Matrix.of fun i j =>
        getS s_cr' (cm.zEntry cr i.val j.val) cr.L_Z
      let U : IntMat (t - s₀) := readUnitUpperH16Mat s_lift U_ptr (t - s₀)
      let d_real : Fin (t - s₀) → ℝ := fun i =>
        (getS s_cr (cm.dEntry cr i.val) cr.L_u0 : ℝ) / (2 : ℝ) ^ (64 * cr.L_res)
      let δ : Fin (t - s₀) → ℝ := fun i => d_real i / (s * (r_rev i)⁻¹) - 1
      let D'_hat : Square (t - s₀) := s⁻¹ • (Matrix.diagonal d_real * T_hat)
      let E_fp : Square (t - s₀) := (1 + Matrix.diagonal δ) * (1 - G_inv)⁻¹ - 1
      let F_eff : Square (t - s₀) := castBasis Z' * (s • D'_hat)⁻¹ - 1
      Z'.IsUpperTriangular ∧ U.det = 1 ∧
      readVecS s_lift' y_ptr L_y (t - s₀) = revVec (U *ᵥ readVecS s_lift z_ptr L_y (t - s₀)) ∧
      (‖action E_fp‖ ≤ η_fp → ‖action F_eff‖ ≤ η_round →
        ‖action (castBasis Z') (intCoords (readVecS s_lift z_ptr L_y (t - s₀)))‖ ≤
          γ * rootDet |(castBasis Z').det| (t - s₀) →
        ∀ s_p : State, s_p.mem = s_lift'.mem →
          s_p.pc = pcAt bs.bPad → s_p.getReg .x1 = pcAt retPad →
          s_p.getReg .x10 = BitVec.ofNat 64 y_pad_ptr →
          s_p.getReg .x11 = BitVec.ofNat 64 y_ptr →
          s_p.getReg .x12 = BitVec.ofNat 64 s₀ →
          s_p.getReg .x13 = BitVec.ofNat 64 (t - s₀) →
          s_p.getReg .x14 = BitVec.ofNat 64 L_y →
          ∃ s_p' : State,
            GuardedRunsLe regions image s_p s_p'
              (9 + 6 * (s₀ * L_y) + 8 * ((t - s₀) * L_y)) (11 + 6 * (s₀ * L_y) + 8 * ((t - s₀) * L_y)) ∧
            s_p'.pc = pcAt retPad ∧
            (∀ r, IsCalleeSaved r → s_p'.getReg r = s_p.getReg r) ∧
            MemOnlyIn s_p s_p' y_pad_ptr (y_pad_ptr + 8 * (t * L_y)) ∧
            let η_tot := η_round + η_fp + η_round * η_fp
            let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS s_p' y_pad_ptr L_y t)))
            readVecS s_lift' y_ptr L_y (t - s₀) ≠ 0 ∧
            w_B ∈ dualLattice (realColumnLattice B) ∧
            w_B ≠ 0 ∧
            ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
              rootDet |(B⁻¹)ᵀ.det| t) := by
  rcases cr with ⟨cr_k, L_Z, L_res, L_mu_hi, w_hi, L_mu_lo, w_lo, L_acc⟩
  dsimp only at hk_eq
  subst hk_eq
  let cr : Compressor.Primal.CompRoundCfg := ⟨t - s₀, L_Z, L_res, L_mu_hi, w_hi, L_mu_lo, w_lo, L_acc⟩
  obtain ⟨s_cr', r_cr, hpc_cr', hcs_cr', hmod_cr', hZ'_tri, _, _, _, _⟩ :=
    Compressor.Primal.compRoundTri_matrix_spec (c := cr) hsl.slCR hcr_v hcm_ok hcm_desc hb_cr hretCR
      hpc_cr hra_cr hx10_cr hcr_fit hd_pos_cr T_hat hTtri hTdiag hT_hi_eq
  have hkLy : (t - s₀) * L_y < 2 ^ 61 := by
    have : (t - s₀) * L_y ≤ t * L_y := Nat.mul_le_mul_right L_y (Nat.sub_le t s₀); omega
  obtain ⟨s_lift', r_lift, hpc_lift', hcs_lift', hmem_lift', hlift_eq⟩ :=
    dualLiftModeB_spec hsl.slLift hy hU hz hsave hdisj_yz hdisj_yU hdisj_yS hdisj_zS hdisj_US
      (by omega) hLy_pos hkLy hretLift hbLift hno_ovf hpc_lift hra_lift
      hx10_lift hx11_lift hx12_lift hx13_lift hx14_lift hx15_lift
  have hUdet : (readUnitUpperH16Mat s_lift U_ptr (t - s₀)).det = 1 :=
    readUnitUpperH16Mat_det s_lift U_ptr (t - s₀)
  refine ⟨s_cr', s_lift', r_cr, hpc_cr', hcs_cr', hmod_cr', r_lift, hpc_lift', hcs_lift', hmem_lift',
    hZ'_tri, hUdet, hlift_eq, ?_⟩
  intro hEfp hFeff hshort s_p hmem hpc_p hra_p h10 h11 h12 h13 h14
  obtain ⟨s_p', r_p, hpc_p', hcs_p', hmem_p', hpad_eq⟩ :=
    dualZeroPad_spec hsl.slPad hs₀.le hy_pad hy.toRead hdisj_pad hLy_pos htLy hretPad
      hpc_p hra_p h10 h11 h12 h13 h14
  have hread_eq : readVecS s_p y_ptr L_y (t - s₀) = readVecS s_lift' y_ptr L_y (t - s₀) := by
    funext i; unfold readVecS getS getU rdW MachineState.getMem; rw [hmem]
  set Z' : IntMat (t - s₀) := Matrix.of fun i j => getS s_cr' (cm.zEntry cr i.val j.val) cr.L_Z
  set d_real : Fin (t - s₀) → ℝ := fun i => (getS s_cr (cm.dEntry cr i.val) cr.L_u0 : ℝ) / (2 : ℝ) ^ (64 * cr.L_res)
  have hd_real_pos : ∀ i : Fin (t - s₀), 0 < d_real i := fun i =>
    div_pos (Int.cast_pos.mpr (hd_pos_cr i)) (by positivity)
  have hZ'_triv : castBasis Z' = (1 + (0 : Square (t - s₀))) * (Matrix.diagonal d_real * T_hat) +
      (castBasis Z' - Matrix.diagonal d_real * T_hat) := by
    rw [add_zero, Matrix.one_mul, add_sub_cancel]
  obtain ⟨hDhat, hsD_det, hZ'_fact, _⟩ :=
    modeB_approx_factorization (dualCapMatrix d (suffixBlock A s₀ hs₀.le)) T_hat G_inv 0
      (castBasis Z' - Matrix.diagonal d_real * T_hat)
      (readUnitUpperH16Mat s_lift U_ptr (t - s₀)) Z' r_rev d_real hs hr_pos hd_real_pos
      hTtri hTdiag hGdet hback hZ'_triv
  have hFeff_eq : (0 : Square (t - s₀)) + (castBasis Z' - Matrix.diagonal d_real * T_hat) *
      (s • (s⁻¹ • (Matrix.diagonal d_real * T_hat)))⁻¹ =
      castBasis Z' * (s • (s⁻¹ • (Matrix.diagonal d_real * T_hat)))⁻¹ - 1 := by
    have hsD_eq : s • (s⁻¹ • (Matrix.diagonal d_real * T_hat)) = Matrix.diagonal d_real * T_hat := by
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [zero_add, sub_mul, hsD_eq, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hsD_eq ▸ hsD_det))]
  rw [hFeff_eq] at hZ'_fact
  refine ⟨s_p', r_p, hpc_p', hcs_p', hmem_p', ?_⟩
  rw [hpad_eq, hread_eq, hlift_eq]
  exact modeB_full_dual_hsvp_transfer ht B Q A U_lll hQ hUlll hfac htri hpos hs₀ hcovol
    d hd_pos hd_le (readUnitUpperH16Mat s_lift U_ptr (t - s₀)) (by rw [hUdet]; decide)
    _ (castBasis Z') _ _ hs hγ hDhat hZ'_fact hEfp hFeff hη_tot
    (readVecS s_lift z_ptr L_y (t - s₀)) hz_nz hshort

end Compressor.Dual
