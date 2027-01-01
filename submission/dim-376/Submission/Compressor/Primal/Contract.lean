import Submission.Compressor.Primal.PrefixFloor
import Submission.Compressor.Primal.CompRound
import Submission.Compressor.Primal.Lift

/-!
# Project 1: End-to-End Relocatable RV64IM Primal Basis Compression Contract

Connects ALL 7 verified, 100% relocatable RV64IM kernels (packed into a single
contiguous 1,555-instruction relocatable code bundle `primalPipelineCode`):
1. `prefixSelectCode`  (71 instrs,  offset `0`):    table-free 24-bit binary-squaring `log2` + 64-bit cross-mul prefix selection
2. `diagIsqrtCode`     (148 instrs, offset `71`):   exact shifted multi-limb diagonal `Nat.sqrt`
3. `diagFloorMaxCode`  (96 instrs,  offset `219`):  diagonal flooring clamp `R_fl[i] = max(R[i], tau)` & `M = max_i R_fl[i]`
4. `diagScaleCode`     (268 instrs, offset `315`):  half-ULP scaled diagonal `d_tilde[i] = round(2^(64*L_res) * H * R_fl[i] / M)`
5. `compRoundTriCode`  (365 instrs, offset `583`):  shared division-free High/Low-split compensated triangular rounding
6. `triBacksubCode`    (376 instrs, offset `948`):  exact signed upper-triangular back-substitution `Z z = v`
7. `primalLiftVecCode` (231 instrs, offset `1324`): exact signed multi-limb basis lift `w = B_prefix * z`

directly to the unconditional HSVP transfer theorems of `Compressor.Primal.Math`
(`primal_hsvp_transfer`, `primal_hsvp_transfer_upperTriangular`,
`primal_hsvp_transfer_floor_fp`, `primal_hsvp_transfer_of_qr`), with explicit
`GuardedRunsLe` cycle bounds, scratch space bounds, `IsCalleeSaved` preservation,
and strict `MemExcept` / `MemOnlyIn` framing.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common
open scoped Matrix

private theorem hbase_sub {base off len : Nat} (hb : 0x1000 + 4 * (base + 1555) < 2 ^ 64)
    (hle : off + len ≤ 1555) : 0x1000 + 4 * (base + off + len) < 2 ^ 64 := by omega

-- =====================================================================
-- Section 1: Contiguous Relocatable Pipeline Code Bundle (1,555 instrs)
-- =====================================================================

def primalOffPrefixSelect : Nat := 0
def primalOffDiagIsqrt    : Nat := 71
def primalOffDiagFloorMax : Nat := 219
def primalOffDiagScale    : Nat := 315
def primalOffCompRoundTri : Nat := 583
def primalOffTriBacksub   : Nat := 948
def primalOffPrimalLift   : Nat := 1324

/-- Single contiguous 100% relocatable RV64IM code bundle for Project 1
(Primal Basis Compression + Triangular Back-Substitution + Coefficient Lift). -/
def primalPipelineCode : List Instruction :=
  prefixSelectCode ++ diagIsqrtCode ++ diagFloorMaxCode ++ diagScaleCode ++
  compRoundTriCode ++ triBacksubCode ++ primalLiftVecCode

theorem primalPipelineCode_length : primalPipelineCode.length = 1555 := by
  unfold primalPipelineCode
  simp only [List.length_append, prefixSelectCode_length, diagIsqrtCode_length,
    diagFloorMaxCode_length, diagScaleCode_length, compRoundTriCode_length,
    triBacksubCode_length, primalLiftVecCode_length]

theorem primalPipelineCode_encodable : primalPipelineCode.all isEncodable = true := by
  unfold primalPipelineCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨prefixSelectCode_encodable, diagIsqrtCode_encodable⟩,
    diagFloorMaxCode_encodable⟩, diagScaleCode_encodable⟩,
    compRoundTriCode_encodable⟩, triBacksubCode_encodable⟩,
    primalLiftVecCode_encodable⟩

theorem primalSlice_prefixSelect {image : Image} {base : Nat}
    (h : SliceAt image base primalPipelineCode) :
    SliceAt image (base + primalOffPrefixSelect) prefixSelectCode := by
  have h1 := h.left.left.left.left.left.left
  unfold primalOffPrefixSelect; rwa [Nat.add_zero]

theorem primalSlice_diagIsqrt {image : Image} {base : Nat}
    (h : SliceAt image base primalPipelineCode) :
    SliceAt image (base + primalOffDiagIsqrt) diagIsqrtCode := by
  have h1 := h.left.left.left.left.left.right
  rwa [prefixSelectCode_length] at h1

theorem primalSlice_diagFloorMax {image : Image} {base : Nat}
    (h : SliceAt image base primalPipelineCode) :
    SliceAt image (base + primalOffDiagFloorMax) diagFloorMaxCode := by
  have h1 := h.left.left.left.left.right
  rwa [List.length_append, prefixSelectCode_length, diagIsqrtCode_length] at h1

theorem primalSlice_diagScale {image : Image} {base : Nat}
    (h : SliceAt image base primalPipelineCode) :
    SliceAt image (base + primalOffDiagScale) diagScaleCode := by
  have h1 := h.left.left.left.right
  rwa [List.length_append, List.length_append, prefixSelectCode_length,
    diagIsqrtCode_length, diagFloorMaxCode_length] at h1

theorem primalSlice_compRoundTri {image : Image} {base : Nat}
    (h : SliceAt image base primalPipelineCode) :
    SliceAt image (base + primalOffCompRoundTri) compRoundTriCode := by
  have h1 := h.left.left.right
  rwa [List.length_append, List.length_append, List.length_append,
    prefixSelectCode_length, diagIsqrtCode_length, diagFloorMaxCode_length,
    diagScaleCode_length] at h1

theorem primalSlice_triBacksub {image : Image} {base : Nat}
    (h : SliceAt image base primalPipelineCode) :
    SliceAt image (base + primalOffTriBacksub) triBacksubCode := by
  have h1 := h.left.right
  rwa [List.length_append, List.length_append, List.length_append, List.length_append,
    prefixSelectCode_length, diagIsqrtCode_length, diagFloorMaxCode_length,
    diagScaleCode_length, compRoundTriCode_length] at h1

theorem primalSlice_primalLift {image : Image} {base : Nat}
    (h : SliceAt image base primalPipelineCode) :
    SliceAt image (base + primalOffPrimalLift) primalLiftVecCode := by
  have h1 := h.right
  rwa [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, prefixSelectCode_length, diagIsqrtCode_length,
    diagFloorMaxCode_length, diagScaleCode_length, compRoundTriCode_length,
    triBacksubCode_length] at h1

-- =====================================================================
-- Section 2: Cycle & Scratch Space Bounds (+ Verified Yukon Metrics)
-- =====================================================================

/-- Worst-case RV64IM cycle bound for `prefixSelectCode` on rank `t`, `L_D`-limb `D[i]`. -/
def prefixSelectTotalCyc (t L_D : Nat) : Nat :=
  10 + t * (605 + 6 * L_D)

/-- Worst-case RV64IM cycle bound for the 5-stage Primal compression pipeline
(`prefixSelect → diagIsqrt → diagFloorMax → diagScale → compRoundTri`). -/
def primalCompressCycles (t L_D : Nat) (ci : DiagIsqrtCfg) (cf : DiagFloorCfg)
    (cs : DiagScaleCfg) (cc : CompRoundCfg) : Nat :=
  prefixSelectTotalCyc t L_D + diagIsqrtTotalCyc ci + diagFloorTotalCyc cf +
    diagScaleTotalCyc cs + compRoundTotalCyc cc

/-- Worst-case RV64IM cycle bound for the 2-stage Lift pipeline
(`triBacksub → primalLiftVec`). -/
def primalLiftCycles (cb : TriBacksubCfg) (cl : LiftVecCfg) : Nat :=
  triBacksubTotalCyc cb + liftVecTotalCyc cl

/-- Total worst-case RV64IM cycle bound for full compression + triangular lift. -/
def primalTotalCycles (t L_D : Nat) (ci : DiagIsqrtCfg) (cf : DiagFloorCfg)
    (cs : DiagScaleCfg) (cc : CompRoundCfg) (cb : TriBacksubCfg) (cl : LiftVecCfg) : Nat :=
  primalCompressCycles t L_D ci cf cs cc + primalLiftCycles cb cl

/-- Peak reusable scratch words needed by `work_ptr` across all 7 stages. -/
def primalPeakWorkWords (ci : DiagIsqrtCfg) (cs : DiagScaleCfg) (cc : CompRoundCfg)
    (cb : TriBacksubCfg) (cl : LiftVecCfg) : Nat :=
  max ci.scratchWords (max DiagFloorCfg.scratchWords
    (max cs.scratchWords (max cc.scratchWords (max cb.scratchWords cl.scratchWords))))

/-- Total byte footprint for intermediate + output buffers + reusable scratch (`work_ptr`)
for a dense `k × k` output matrix `Z`. -/
def primalPipelineBytes (ci : DiagIsqrtCfg) (cs : DiagScaleCfg) (cc : CompRoundCfg)
    (cb : TriBacksubCfg) (cl : LiftVecCfg) : Nat :=
  8 * (cc.k * ci.L_r + cc.k * ci.L_r + ci.L_r + cc.k * cc.L_u0 +
       cc.k * cc.k * cc.L_Z + cb.k * cb.L_z + cl.t * cl.L_v +
       primalPeakWorkWords ci cs cc cb cl)

/-- Concrete verified RV64IM cycle & memory metrics across Yukon benchmark ranks
`k ∈ {16, 64, 256, 1024}` (matching `primal-design.md` §4.2; all cycles `< 2^45 ≪ 2^256`
and all working sets `< 64 MiB ≪ 2^64`). -/
theorem primal_yukon_metrics :
    primalTotalCycles 16 4 ⟨16, 4, 0, 2⟩ ⟨16, 2⟩ ⟨16, 2, 1, 2⟩
      ⟨16, 1, 1, 2, 1, 2, 1, 4⟩ ⟨16, 1, 1, 1, 3⟩ ⟨16, 16, 1, 1, 2⟩ < 2 ^ 24 ∧
    primalPipelineBytes ⟨16, 4, 0, 2⟩ ⟨16, 2, 1, 2⟩
      ⟨16, 1, 1, 2, 1, 2, 1, 4⟩ ⟨16, 1, 1, 1, 3⟩ ⟨16, 16, 1, 1, 2⟩ < 2 ^ 16 ∧
    primalTotalCycles 64 6 ⟨64, 6, 0, 3⟩ ⟨64, 3⟩ ⟨64, 3, 2, 3⟩
      ⟨64, 1, 2, 2, 1, 2, 1, 5⟩ ⟨64, 1, 2, 2, 5⟩ ⟨64, 64, 1, 2, 4⟩ < 2 ^ 29 ∧
    primalPipelineBytes ⟨64, 6, 0, 3⟩ ⟨64, 3, 2, 3⟩
      ⟨64, 1, 2, 2, 1, 2, 1, 5⟩ ⟨64, 1, 2, 2, 5⟩ ⟨64, 64, 1, 2, 4⟩ < 2 ^ 17 ∧
    primalTotalCycles 256 16 ⟨256, 16, 0, 8⟩ ⟨256, 8⟩ ⟨256, 8, 3, 4⟩
      ⟨256, 1, 3, 5, 4, 5, 4, 10⟩ ⟨256, 1, 4, 4, 9⟩ ⟨256, 256, 2, 4, 8⟩ < 2 ^ 37 ∧
    primalPipelineBytes ⟨256, 16, 0, 8⟩ ⟨256, 8, 3, 4⟩
      ⟨256, 1, 3, 5, 4, 5, 4, 10⟩ ⟨256, 1, 4, 4, 9⟩ ⟨256, 256, 2, 4, 8⟩ < 2 ^ 20 ∧
    primalTotalCycles 1024 59 ⟨1024, 59, 1, 30⟩ ⟨1024, 30⟩ ⟨1024, 30, 10, 14⟩
      ⟨1024, 4, 10, 14, 13, 14, 13, 28⟩ ⟨1024, 4, 14, 14, 29⟩ ⟨1024, 1024, 5, 14, 28⟩ < 2 ^ 45 ∧
    primalPipelineBytes ⟨1024, 59, 1, 30⟩ ⟨1024, 30, 10, 14⟩
      ⟨1024, 4, 10, 14, 13, 14, 13, 28⟩ ⟨1024, 4, 14, 14, 29⟩ ⟨1024, 1024, 5, 14, 28⟩ < 2 ^ 26 := by
  decide

-- =====================================================================
-- Section 3: Approximate-Prefix & Lift Algebraic Bridge Theorems
-- =====================================================================

/-- Generalization of `primal_hsvp_transfer` allowing a fixed-point prefix-selection
approximation factor `α_sel` (`prefixGeoMean r k ≤ α_sel * prefixGeoMean r t`), such as
`α_sel = 2^((2^(-24) + 2^(-60))/2) * √((1 + ε_D) / (1 - ε_D))` from `prefixSelect_geoMean_bound`. -/
theorem primal_hsvp_transfer_approx_prefix {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t)
    (A_orig : Square t) (htri : A_orig.IsUpperTriangular)
    (hpos : ∀ i : Fin t, 0 < A_orig i i) {α_sel : ℝ}
    (hg : prefixGeoMean (fun i => A_orig i i) k ≤ α_sel * prefixGeoMean (fun i => A_orig i i) t)
    (d : Fin k → ℝ) (hd : ∀ i, 1 ≤ d i)
    (Z : IntMatrix k) (F_tot : Square k) {s γ η : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ : castIntMatrix Z = (1 + F_tot) * (s • diagonalScale d (leading A_orig hkt)))
    (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    {z : Fin k → ℤ} (hz : z ≠ 0)
    (hshort : l2Norm (castIntMatrix Z *ᵥ realVec z) ≤ γ * rootDet |(castIntMatrix Z).det| k) :
    Z.det ≠ 0 ∧
    A_orig *ᵥ realVec (padVec hkt z) ≠ 0 ∧
    l2Norm (A_orig *ᵥ realVec (padVec hkt z)) ≤
      ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * α_sel * γ *
        rootDet |A_orig.det| t := by
  let A_pre := leading A_orig hkt
  let A_fl := diagonalScale d A_pre
  have hpre_pos : 0 < A_pre.det := by
    rw [leading_det_eq_prefixProd A_orig htri hkt]; exact prefixProd_pos (fun i => A_orig i i) hpos hkt
  have hd_pos : ∀ i, 0 < d i := fun i => lt_of_lt_of_le zero_lt_one (hd i)
  have hfl_det : A_fl.det ≠ 0 := by
    rw [diagonalScale_det]; exact mul_ne_zero (Finset.prod_pos fun i _ => hd_pos i).ne' hpre_pos.ne'
  have hshort_clm : ‖action (castIntMatrix Z) (intVec z)‖ ≤ γ * rootDet |(castIntMatrix Z).det| k := by
    simpa only [intVec, ← l2Norm_mulVec] using hshort
  obtain ⟨hRdet, hfl_bound⟩ :=
    transfer_of_relative_error hk0.ne' A_fl (castIntMatrix Z) F_tot hs hγ hfl_det hZ hF hη (intVec z) hshort_clm
  have hZdet : Z.det ≠ 0 := fun h0 => hRdet (by rw [castIntMatrix_det, h0, Int.cast_zero])
  have hroot_pre : rootDet |A_pre.det| k ≤ α_sel * rootDet |A_orig.det| t := by
    have hfull_eq : A_orig.det = prefixProd (fun i => A_orig i i) t := by
      have h := leading_det_eq_prefixProd A_orig htri le_rfl
      have hcast : Fin.castLE (le_refl t) = id := by funext i; rfl
      rw [leading, hcast, Matrix.submatrix_id_id] at h; exact h
    have hfull_pos : 0 < prefixProd (fun i => A_orig i i) t := prefixProd_pos (fun i => A_orig i i) hpos le_rfl
    rw [leading_det_eq_prefixProd A_orig htri hkt, hfull_eq,
      abs_of_pos (prefixProd_pos (fun i => A_orig i i) hpos hkt), abs_of_pos hfull_pos]
    exact hg
  have hfl_root : rootDet |A_fl.det| k = rootDet (∏ i : Fin k, d i) k * rootDet |A_pre.det| k :=
    diagonalScale_rootDet d (fun i => (hd_pos i).le) A_pre
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  have hratio_nn : 0 ≤ (1 + η) / (1 - η) := div_nonneg (by linarith) (by linarith)
  have hprod_nn : 0 ≤ rootDet (∏ i : Fin k, d i) k := rootDet_nonneg (Finset.prod_nonneg fun i _ => (hd_pos i).le)
  refine ⟨hZdet, leading_mulVec_pad_ne_zero A_orig htri hpos hkt hz, ?_⟩
  calc
    l2Norm (A_orig *ᵥ realVec (padVec hkt z))
        = l2Norm (A_pre *ᵥ realVec z) := leading_mulVec_pad_norm A_orig htri hkt z
    _ ≤ l2Norm (A_fl *ᵥ realVec z) := diagonalScale_lift_norm_int d hd A_pre z
    _ = ‖action A_fl (intVec z)‖ := l2Norm_mulVec A_fl (realVec z)
    _ ≤ ((1 + η) / (1 - η)) * γ * rootDet |A_fl.det| k := hfl_bound
    _ = ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ * rootDet |A_pre.det| k := by rw [hfl_root]; ring
    _ ≤ ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ * (α_sel * rootDet |A_orig.det| t) := by gcongr
    _ = ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * α_sel * γ * rootDet |A_orig.det| t := by ring

/-- Sharpened AM-GM upper-triangular transfer with approximate prefix factor `α_sel`
and QR + unimodular lift to an arbitrary full-rank basis `B` (`B * U = Q * A_orig`). -/
theorem primal_hsvp_transfer_approx_prefix_upperTriangular_of_qr {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t)
    (B Q A_orig : Square t) (U : IntMatrix t)
    (hQ : Qᵀ * Q = 1) (hU : |(U.det : ℝ)| = 1) (hfac : B * castIntMatrix U = Q * A_orig)
    (htri : A_orig.IsUpperTriangular) (hpos : ∀ i : Fin t, 0 < A_orig i i)
    {α_sel : ℝ}
    (hg : prefixGeoMean (fun i => A_orig i i) k ≤ α_sel * prefixGeoMean (fun i => A_orig i i) t)
    (d : Fin k → ℝ) (hd : ∀ i, 1 ≤ d i)
    (Z : IntMatrix k) (F_tot : Square k) {s γ η δ_det : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ : castIntMatrix Z = (1 + F_tot) * (s • diagonalScale d (leading A_orig hkt)))
    (hFtri : F_tot.IsUpperTriangular) (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    (havg : (∑ i : Fin k, |F_tot i i|) / (k : ℝ) ≤ δ_det)
    {z : Fin k → ℤ} (hz : z ≠ 0)
    (hshort : l2Norm (castIntMatrix Z *ᵥ realVec z) ≤ γ * rootDet |(castIntMatrix Z).det| k) :
    let u_vec : Fin t → ℤ := U *ᵥ padVec hkt z
    Z.det ≠ 0 ∧
    B *ᵥ realVec u_vec ≠ 0 ∧
    l2Norm (B *ᵥ realVec u_vec) ≤
      ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * α_sel * γ *
        rootDet |B.det| t := by
  intro u_vec
  let A_pre := leading A_orig hkt
  let A_fl := diagonalScale d A_pre
  have hpre_pos : 0 < A_pre.det := by
    rw [leading_det_eq_prefixProd A_orig htri hkt]; exact prefixProd_pos (fun i => A_orig i i) hpos hkt
  have hd_pos : ∀ i, 0 < d i := fun i => lt_of_lt_of_le zero_lt_one (hd i)
  have hfl_det : A_fl.det ≠ 0 := by
    rw [diagonalScale_det]; exact mul_ne_zero (Finset.prod_pos fun i _ => hd_pos i).ne' hpre_pos.ne'
  have hshort_clm : ‖action (castIntMatrix Z) (intVec z)‖ ≤ γ * rootDet |(castIntMatrix Z).det| k := by
    simpa only [intVec, ← l2Norm_mulVec] using hshort
  obtain ⟨hRdet, hfl_bound⟩ :=
    transfer_of_upperTriangular_amgm hk0.ne' A_fl (castIntMatrix Z) F_tot hs hγ hfl_det hZ
      hFtri hF hη havg (intVec z) hshort_clm
  have hZdet : Z.det ≠ 0 := fun h0 => hRdet (by rw [castIntMatrix_det, h0, Int.cast_zero])
  have hroot_pre : rootDet |A_pre.det| k ≤ α_sel * rootDet |A_orig.det| t := by
    have hfull_eq : A_orig.det = prefixProd (fun i => A_orig i i) t := by
      have h := leading_det_eq_prefixProd A_orig htri le_rfl
      have hcast : Fin.castLE (le_refl t) = id := by funext i; rfl
      rw [leading, hcast, Matrix.submatrix_id_id] at h; exact h
    have hfull_pos : 0 < prefixProd (fun i => A_orig i i) t := prefixProd_pos (fun i => A_orig i i) hpos le_rfl
    rw [leading_det_eq_prefixProd A_orig htri hkt, hfull_eq,
      abs_of_pos (prefixProd_pos (fun i => A_orig i i) hpos hkt), abs_of_pos hfull_pos]
    exact hg
  have hfl_root : rootDet |A_fl.det| k = rootDet (∏ i : Fin k, d i) k * rootDet |A_pre.det| k :=
    diagonalScale_rootDet d (fun i => (hd_pos i).le) A_pre
  have hδ0 : 0 ≤ δ_det := le_trans (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) havg
  have hratio_nn : 0 ≤ (1 + δ_det) / (1 - η) := div_nonneg (by linarith) (by linarith)
  have hprod_nn : 0 ≤ rootDet (∏ i : Fin k, d i) k := rootDet_nonneg (Finset.prod_nonneg fun i _ => (hd_pos i).le)
  have hnorm_A : l2Norm (A_orig *ᵥ realVec (padVec hkt z)) ≤
      ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * α_sel * γ * rootDet |A_orig.det| t :=
    calc
      l2Norm (A_orig *ᵥ realVec (padVec hkt z))
          = l2Norm (A_pre *ᵥ realVec z) := leading_mulVec_pad_norm A_orig htri hkt z
      _ ≤ l2Norm (A_fl *ᵥ realVec z) := diagonalScale_lift_norm_int d hd A_pre z
      _ = ‖action A_fl (intVec z)‖ := l2Norm_mulVec A_fl (realVec z)
      _ ≤ ((1 + δ_det) / (1 - η)) * γ * rootDet |A_fl.det| k := hfl_bound
      _ = ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ * rootDet |A_pre.det| k := by rw [hfl_root]; ring
      _ ≤ ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ * (α_sel * rootDet |A_orig.det| t) := by gcongr
      _ = ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * α_sel * γ * rootDet |A_orig.det| t := by ring
  have hv_eq : B *ᵥ realVec u_vec = Q *ᵥ (A_orig *ᵥ realVec (padVec hkt z)) := by
    calc
      B *ᵥ realVec u_vec = B *ᵥ (castIntMatrix U *ᵥ realVec (padVec hkt z)) := by rw [castIntMatrix_mulVec]
      _ = (B * castIntMatrix U) *ᵥ realVec (padVec hkt z) := by rw [Matrix.mulVec_mulVec]
      _ = (Q * A_orig) *ᵥ realVec (padVec hkt z) := by rw [hfac]
      _ = Q *ᵥ (A_orig *ᵥ realVec (padVec hkt z)) := by rw [← Matrix.mulVec_mulVec]
  have hQdet : |Q.det| = 1 := by
    have h := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp; rw [sq_abs, one_pow, sq]; exact h
  have hdet : |A_orig.det| = |B.det| := by
    have h := congrArg (fun X : Square t => |X.det|) hfac
    simpa only [Matrix.det_mul, abs_mul, castIntMatrix_det, hU, hQdet, mul_one, one_mul] using h.symm
  have hne_A := leading_mulVec_pad_ne_zero A_orig htri hpos hkt hz
  refine ⟨hZdet, ?_, ?_⟩
  · intro h0; apply hne_A
    rw [← l2Norm_eq_zero_iff, ← orthogonal_l2Norm Q hQ, ← hv_eq, h0, l2Norm_eq_zero_iff]
  · rw [hv_eq, orthogonal_l2Norm Q hQ, ← hdet]; exact hnorm_A

/-- Exact equality between the integer vector computed by `primalLiftVecCode`
and the real matrix-vector product `castIntMatrix B_red *ᵥ realVec (padVec hkt z)`. -/
theorem primalLiftVec_eq_mulVec_pad {t k : ℕ} (hkt : k ≤ t)
    (B_red : IntMatrix t) (z : Fin k → ℤ) (w : Fin t → ℤ)
    (hw : ∀ r : Fin t, w r = ∑ j ∈ Finset.range k,
      (if hj : j < k then B_red r ⟨j, lt_of_lt_of_le hj hkt⟩ * z ⟨j, hj⟩ else 0)) :
    realVec w = castIntMatrix B_red *ᵥ realVec (padVec hkt z) := by
  ext r
  simp only [realVec, Matrix.mulVec, dotProduct, castIntMatrix, Matrix.map_apply, padVec]
  rw [hw r]
  push_cast
  let f : ℕ → ℝ := fun j =>
    if hj : j < t then (B_red r ⟨j, hj⟩ : ℝ) * (if hjk : j < k then (z ⟨j, hjk⟩ : ℝ) else 0) else 0
  have h1 : (∑ j ∈ Finset.range k,
      ((if hj : j < k then B_red r ⟨j, lt_of_lt_of_le hj hkt⟩ * z ⟨j, hj⟩ else 0 : ℤ) : ℝ)) =
      ∑ j ∈ Finset.range k, f j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hjt : j < t := lt_of_lt_of_le hjk hkt
    dsimp only [f]; rw [dite_eq_left hjk, dite_eq_left hjt, dite_eq_left hjk, Int.cast_mul]
  have h2 : (∑ j ∈ Finset.range k, f j) = ∑ j ∈ Finset.range t, f j := by
    refine Finset.sum_subset (Finset.range_mono hkt) fun j _ hnj => ?_
    have hnk : ¬j < k := fun h => hnj (Finset.mem_range.mpr h)
    dsimp only [f]
    by_cases hjt : j < t
    · rw [dite_eq_left hjt, dite_eq_right hnk, mul_zero]
    · rw [dite_eq_right hjt]
  have h3 : (∑ j ∈ Finset.range t, f j) = ∑ j : Fin t, f j.val := (Fin.sum_univ_eq_sum_range f t).symm
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]; rw [dite_eq_left j.isLt]
  by_cases hjk : j.val < k
  · rw [dite_eq_left hjk, dite_eq_left hjk]
  · rw [dite_eq_right hjk, dite_eq_right hjk, Int.cast_zero]

/-- Exact upper-triangular back-substitution equation rewrite: for upper-triangular `Z`
and `v = Z *ᵥ z`, row `i` satisfies `v i = ∑ j ∈ Finset.Ico i k, Z i j * z j`. -/
theorem upperTriangular_mulVec_eq_Ico {k : ℕ} (Z : IntMatrix k) (hZ : Z.IsUpperTriangular)
    (z : Fin k → ℤ) (i : Fin k) :
    (Z *ᵥ z) i = ∑ j ∈ Finset.Ico i.val k,
      (if hj : j < k then Z i ⟨j, hj⟩ * z ⟨j, hj⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  let f : ℕ → ℤ := fun j => if hj : j < k then Z i ⟨j, hj⟩ * z ⟨j, hj⟩ else 0
  have h1 : (∑ j : Fin k, Z i j * z j) = ∑ j ∈ Finset.range k, f j := by
    rw [← Fin.sum_univ_eq_sum_range f k]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]; rw [dite_eq_left j.isLt]
  rw [h1]
  symm
  refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun j hj hni => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hlt : (⟨j, hjk⟩ : Fin k) < i := by
    change j < i.val
    by_contra hge
    exact hni (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hge, hjk⟩)
  change (if hj : j < k then Z i ⟨j, hj⟩ * z ⟨j, hj⟩ else 0) = 0
  rw [dite_eq_left hjk, hZ hlt, zero_mul]

-- =====================================================================
-- Section 4: Master End-to-End Relocatable RV64IM Contracts
-- =====================================================================

/-- **Stage 1 Relocatable RV64IM Prefix-Selection Contract:**
Executes `prefixSelectCode` out of `SliceAt image base primalPipelineCode` with zero memory
writes, `≤ prefixSelectTotalCyc t L_D` cycles, `IsCalleeSaved` preservation, and proves the
exact `prefixGeoMean` near-optimality factor `2^((2^(-24) + 2^(-60))/2) * √((1+ε_D)/(1-ε_D))`. -/
theorem primal_rv64_prefix_select_contract
    {regions : MemoryRegions} {image : Image} {base : Nat}
    (hslice : SliceAt image base primalPipelineCode)
    {D_ptr t L_D ret1 : Nat} {s0 : State}
    (hD_buf : BufOk regions image D_ptr (t * L_D) false)
    (ht_pos : 1 ≤ t) (ht_le : t ≤ 2048) (hLD_pos : 0 < L_D) (hLD_le : L_D ≤ 2048)
    (hD_pos : ∀ i, i < t → 0 < getU s0 (D_ptr + 8 * (i * L_D)) L_D)
    (hret1 : 0x1000 + 4 * ret1 < 2 ^ 64) (hpc0 : s0.pc = pcAt (base + primalOffPrefixSelect))
    (hra0 : s0.getReg .x1 = pcAt ret1) (hx10_0 : s0.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11_0 : s0.getReg .x11 = BitVec.ofNat 64 t) (hx12_0 : s0.getReg .x12 = BitVec.ofNat 64 L_D)
    (A_orig : Square t) (hpos_orig : ∀ i : Fin t, 0 < A_orig i i)
    {P : ℕ} {ε_D : ℝ} (hε0 : 0 ≤ ε_D) (hε1 : ε_D < 1)
    (hD_lo : ∀ i : Fin t, (1 - ε_D) * (A_orig i i) ^ 2 ≤ (getU s0 (D_ptr + 8 * (i.val * L_D)) L_D : ℝ) / (2 : ℝ) ^ P)
    (hD_hi : ∀ i : Fin t, (getU s0 (D_ptr + 8 * (i.val * L_D)) L_D : ℝ) / (2 : ℝ) ^ P ≤ (1 + ε_D) * (A_orig i i) ^ 2) :
    let logs := fun i => intLog2BinSq (getU s0 (D_ptr + 8 * (i * L_D)) L_D) 24
    let k := prefixSelectRef logs t
    ∃ s1 : State,
      GuardedRunsLe regions image s0 s1 (10 + t * (555 + 6 * L_D)) (prefixSelectTotalCyc t L_D) ∧
      s1.pc = pcAt ret1 ∧ s1.mem = s0.mem ∧
      (∀ r, IsCalleeSaved r → s1.getReg r = s0.getReg r) ∧
      s1.getReg .x10 = BitVec.ofNat 64 k ∧ 1 ≤ k ∧ k ≤ t ∧
      (∀ j, 1 ≤ j → j ≤ t →
        prefixGeoMean (fun i => A_orig i i) k ≤
          (2 : ℝ) ^ (((1 : ℝ) / (2 : ℝ) ^ 24 + 1 / (2 : ℝ) ^ 60) / 2) *
            Real.sqrt ((1 + ε_D) / (1 - ε_D)) * prefixGeoMean (fun i => A_orig i i) j) := by
  dsimp only
  obtain ⟨s1, r1, hp1, hm1, hcs1, hx10_1, hk1, hkt, hmin⟩ :=
    prefixSelect_spec (primalSlice_prefixSelect hslice) hD_buf ht_pos ht_le hLD_pos hLD_le
      hD_pos hret1 hpc0 hra0 hx10_0 hx11_0 hx12_0
  refine ⟨s1, r1, hp1, hm1, hcs1, hx10_1, hk1, hkt, fun j hj1 hjt => ?_⟩
  exact prefixSelect_geoMean_bound (fun i => A_orig i i)
    (fun i => getU s0 (D_ptr + 8 * (i * L_D)) L_D) hpos_orig hD_pos hε0 hε1 hD_lo hD_hi
    hk1 hkt hmin j hj1 hjt

/-- **Stages 2–5 Relocatable RV64IM Compression Core Contract
(`diagIsqrtCode` + `diagFloorMaxCode` + `diagScaleCode` + `compRoundTriCode`):**
Executes all 4 fixed-point numerical compression stages out of `SliceAt image base primalPipelineCode`
with exact `GuardedRunsLe` cycle bounds, `IsCalleeSaved` + `MemExcept` framing, exact
`diagonalFloor` correspondence, half-ULP `d_tilde` error bound, and exact upper-triangular
matrix factorization `castIntMatrix Z = (1 + F_round) * (Matrix.diagonal d_real * U_hi) + E_acc`! -/
theorem primal_rv64_compress_core_spec
    {regions : MemoryRegions} {image : Image} {base : Nat}
    (hslice : SliceAt image base primalPipelineCode)
    (hbase : 0x1000 + 4 * (base + primalPipelineCode.length) < 2 ^ 64)
    {ci : DiagIsqrtCfg} {mi : DiagIsqrtMem} {si0 : State} {reti : Nat}
    (hci : ci.Valid) (hmi : mi.Ok regions image ci) (hdesci : mi.DescMatches ci si0)
    (hreti : 0x1000 + 4 * reti < 2 ^ 64) (hpci : si0.pc = pcAt (base + primalOffDiagIsqrt))
    (hrai : si0.getReg .x1 = pcAt reti) (hx10i : si0.getReg .x10 = BitVec.ofNat 64 mi.desc_ptr)
    {cf : DiagFloorCfg} {mf : DiagFloorMem} {sf0 : State} {retf : Nat}
    (hcf : cf.Valid) (hmf : mf.Ok regions image cf) (hdescf : mf.DescMatches cf sf0)
    (hretf : 0x1000 + 4 * retf < 2 ^ 64) (hpcf : sf0.pc = pcAt (base + primalOffDiagFloorMax))
    (hraf : sf0.getReg .x1 = pcAt retf) (hx10f : sf0.getReg .x10 = BitVec.ofNat 64 mf.desc_ptr)
    {cs : DiagScaleCfg} {ms : DiagScaleMem} {ss0 : State} {rets : Nat}
    (hcs : cs.Valid) (hms : ms.Ok regions image cs) (hdescs : ms.DescMatches cs ss0)
    (hrets : 0x1000 + 4 * rets < 2 ^ 64) (hpcs : ss0.pc = pcAt (base + primalOffDiagScale))
    (hras : ss0.getReg .x1 = pcAt rets) (hx10s : ss0.getReg .x10 = BitVec.ofNat 64 ms.desc_ptr)
    (hM_pos : 0 < getU ss0 ms.m_ptr cs.L_r)
    (hscale_fit : ∀ i < cs.k, diagScaleRef (getU ss0 ms.h_ptr cs.L_r) (getU ss0 ms.m_ptr cs.L_r) cs.L_res (getU ss0 (ms.rflEntry cs i) cs.L_r) < 2 ^ (64 * cs.L_u0 - 1))
    {cc : CompRoundCfg} {mc : CompRoundMem} {sc0 : State} {retc : Nat}
    (hcc : cc.Valid) (hmc : mc.Ok regions image cc) (hdescc : mc.DescMatches cc sc0)
    (hretc : 0x1000 + 4 * retc < 2 ^ 64) (hpcc : sc0.pc = pcAt (base + primalOffCompRoundTri))
    (hrac : sc0.getReg .x1 = pcAt retc) (hx10c : sc0.getReg .x10 = BitVec.ofNat 64 mc.desc_ptr)
    (hcfit : CompRoundFit cc
      (fun i => getS sc0 (mc.dEntry cc i) cc.L_u0)
      (fun i j => getS sc0 (mc.uHiEntry cc i j) cc.L_mu_hi)
      (fun i j => getS sc0 (mc.uLoEntry cc i j) cc.L_mu_lo))
    (hd_pos : ∀ i : Fin cc.k, 0 < getS sc0 (mc.dEntry cc i.val) cc.L_u0)
    (U_hi : Square cc.k) (hU_tri : U_hi.IsUpperTriangular) (hU_diag : ∀ i : Fin cc.k, U_hi i i = 1)
    (hU_hi_eq : ∀ i j : Fin cc.k, i < j →
      U_hi i j = (getS sc0 (mc.uHiEntry cc i.val j.val) cc.L_mu_hi : ℝ) / (2 : ℝ) ^ (64 * cc.w_hi)) :
    (∃ si1 : State, GuardedRunsLe regions image si0 si1 (diagIsqrtTotalCyc ci) (diagIsqrtTotalCyc ci) ∧
      si1.pc = pcAt reti ∧ (∀ r, IsCalleeSaved r → si1.getReg r = si0.getReg r) ∧
      MemExcept si0 si1 (mi.ModRange ci) ∧
      (∀ i < ci.k, getU si1 (mi.rEntry ci i) ci.L_r = Nat.sqrt (getU si0 (mi.dEntry ci i) ci.L_D * 2 ^ (64 * ci.shiftQ)))) ∧
    (∃ sf1 : State, GuardedRunsLe regions image sf0 sf1 (diagFloorTotalCyc cf) (diagFloorTotalCyc cf) ∧
      sf1.pc = pcAt retf ∧ (∀ r, IsCalleeSaved r → sf1.getReg r = sf0.getReg r) ∧
      MemExcept sf0 sf1 (mf.ModRange cf) ∧
      (∀ i < cf.k, getU sf1 (mf.rFlEntry cf i) cf.L_r = max (getU sf0 (mf.rInEntry cf i) cf.L_r) (getU sf0 mf.tau_ptr cf.L_r)) ∧
      (∀ i < cf.k, max (getU sf0 (mf.rInEntry cf i) cf.L_r) (getU sf0 mf.tau_ptr cf.L_r) ≤ getU sf1 mf.m_out_ptr cf.L_r) ∧
      (∃ i₀ < cf.k, getU sf1 mf.m_out_ptr cf.L_r = max (getU sf0 (mf.rInEntry cf i₀) cf.L_r) (getU sf0 mf.tau_ptr cf.L_r))) ∧
    (∃ ss1 : State, GuardedRunsLe regions image ss0 ss1 (diagScaleTotalCyc cs) (diagScaleTotalCyc cs) ∧
      ss1.pc = pcAt rets ∧ (∀ r, IsCalleeSaved r → ss1.getReg r = ss0.getReg r) ∧
      MemExcept ss0 ss1 (ms.ModRange cs) ∧
      (∀ i < cs.k, getS ss1 (ms.dEntry cs i) cs.L_u0 =
        (diagScaleRef (getU ss0 ms.h_ptr cs.L_r) (getU ss0 ms.m_ptr cs.L_r) cs.L_res (getU ss0 (ms.rflEntry cs i) cs.L_r) : Int))) ∧
    (let scale_r : ℝ := (2 : ℝ) ^ (64 * cc.L_res)
     let d_fn := fun i => getS sc0 (mc.dEntry cc i) cc.L_u0
     let uhi_fn := fun i j => getS sc0 (mc.uHiEntry cc i j) cc.L_mu_hi
     let ulo_fn := fun i j => getS sc0 (mc.uLoEntry cc i j) cc.L_mu_lo
     let d_real : Fin cc.k → ℝ := fun i => (d_fn i.val : ℝ) / scale_r
     ∃ sc1 : State, GuardedRunsLe regions image sc0 sc1 (compRoundTotalCyc cc) (compRoundTotalCyc cc) ∧
      sc1.pc = pcAt retc ∧ (∀ r, IsCalleeSaved r → sc1.getReg r = sc0.getReg r) ∧
      MemExcept sc0 sc1 (mc.ModRange cc) ∧
      let Z : IntMatrix cc.k := Matrix.of fun i j => getS sc1 (mc.zEntry cc i.val j.val) cc.L_Z
      let F_round : Square cc.k := Matrix.of fun i j =>
        (-(compRoundENegRef cc d_fn uhi_fn ulo_fn i.val j.val : ℝ) / scale_r) / d_real j
      let E_acc : Square cc.k := castIntMatrix Z - (1 + F_round) * (Matrix.diagonal d_real * U_hi)
      Z.IsUpperTriangular ∧ F_round.IsUpperTriangular ∧
      (∀ i j : Fin cc.k, |F_round i j| ≤ 1 / (2 * d_real j)) ∧
      (∀ i j : Fin cc.k, j ≤ i → E_acc i j = 0) ∧
      (∀ i j : Fin cc.k, i < j →
        |E_acc i j| ≤ 1 / scale_r +
          (1 / 2) * ∑ l ∈ Finset.Ico i.val j.val,
            |(ulo_fn l j.val : ℝ) / (2 : ℝ) ^ (64 * cc.w_lo) -
             (uhi_fn l j.val : ℝ) / (2 : ℝ) ^ (64 * cc.w_hi)|)) := by
  rw [primalPipelineCode_length] at hbase
  have hsl_i := primalSlice_diagIsqrt hslice
  have hsl_f := primalSlice_diagFloorMax hslice
  have hsl_s := primalSlice_diagScale hslice
  have hsl_c := primalSlice_compRoundTri hslice
  clear hslice
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact diagIsqrt_spec hsl_i hci hmi hdesci
      (by rw [diagIsqrtCode_length]; exact hbase_sub hbase (by decide)) hreti hpci hrai hx10i
  · exact diagFloorMax_spec hsl_f hcf hmf hdescf
      (by rw [diagFloorMaxCode_length]; exact hbase_sub hbase (by decide)) hretf hpcf hraf hx10f
  · exact diagScale_spec hsl_s hcs hms hdescs
      (by rw [diagScaleCode_length]; exact hbase_sub hbase (by decide)) hrets hpcs hras hx10s hM_pos hscale_fit
  · exact compRoundTri_matrix_spec hsl_c hcc hmc hdescc
      (by rw [compRoundTriCode_length]; exact hbase_sub hbase (by decide)) hretc hpcc hrac hx10c
      hcfit hd_pos U_hi hU_tri hU_diag hU_hi_eq

/-- **Master End-to-End Relocatable RV64IM Triangular Back-Substitution + Lift HSVP Transfer Contract:**
Executes `triBacksubCode` (recovering `z_ex` from `v_Z = Z *ᵥ z_ex` into `mb.z_vec_ptr`),
hands the SAME memory buffer directly to `primalLiftVecCode` (producing `w_rv64 = B_red *ᵥ pad z_ex`),
and proves `w_rv64 ≠ 0` and the sharpened unconditional AM-GM + QR HSVP transfer bound! -/
theorem primal_rv64_end_to_end_lift_hsvp_transfer
    {regions : MemoryRegions} {image : Image} {base : Nat}
    (hslice : SliceAt image base primalPipelineCode)
    (hbase : 0x1000 + 4 * (base + primalPipelineCode.length) < 2 ^ 64)
    {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t)
    (B Q A_orig : Square t) (U B_red : IntMatrix t)
    (hQ : Qᵀ * Q = 1) (hU : |(U.det : ℝ)| = 1)
    (hfac : B * castIntMatrix U = Q * A_orig)
    (hBred : castIntMatrix B_red = B * castIntMatrix U)
    (htri_orig : A_orig.IsUpperTriangular) (hpos_orig : ∀ i : Fin t, 0 < A_orig i i)
    {α_sel : ℝ}
    (hg : prefixGeoMean (fun i => A_orig i i) k ≤ α_sel * prefixGeoMean (fun i => A_orig i i) t)
    (τ : ℝ) (Z : IntMatrix k) (hZ_tri : Z.IsUpperTriangular) (F_tot : Square k)
    {s γ η δ_det : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ_eq : castIntMatrix Z = (1 + F_tot) * (s • diagonalFloor (leading A_orig hkt) τ))
    (hFtri : F_tot.IsUpperTriangular) (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    (havg : (∑ i : Fin k, |F_tot i i|) / (k : ℝ) ≤ δ_det)
    {z_ex : Fin k → ℤ} (hz_ne : z_ex ≠ 0)
    (hshort : l2Norm (castIntMatrix Z *ᵥ realVec z_ex) ≤ γ * rootDet |(castIntMatrix Z).det| k)
    -- Stage 6: triBacksubCode
    {cb : TriBacksubCfg} {mb : TriBacksubMem} {sb0 : State} {retb : Nat}
    (hcb_k : cb.k = k) (hcb : cb.Valid) (hmb : mb.Ok regions image cb)
    (hdescb : mb.DescMatches cb sb0) (hretb : 0x1000 + 4 * retb < 2 ^ 64)
    (hpcb : sb0.pc = pcAt (base + primalOffTriBacksub)) (hrab : sb0.getReg .x1 = pcAt retb)
    (hx10b : sb0.getReg .x10 = BitVec.ofNat 64 mb.desc_ptr)
    (hZ_mem : ∀ i : Fin k, ∀ j : Fin k, getS sb0 (mb.zMatEntry cb i.val j.val) cb.L_Z = Z i j)
    (hZ_diag_pos : ∀ i : Fin k, 0 < Z i i)
    (hvZ_mem : ∀ i : Fin k, getS sb0 (mb.vEntry cb i.val) cb.L_v = (Z *ᵥ z_ex) i)
    (hfit_rhs : ∀ i < cb.k, ∀ m' ≤ cb.k - (i + 1),
      let rem := getS sb0 (mb.vEntry cb i) cb.L_v -
        ∑ r ∈ Finset.range m', getS sb0 (mb.zMatEntry cb i (i + 1 + r)) cb.L_Z *
          (if h : i + 1 + r < k then z_ex ⟨i + 1 + r, h⟩ else 0);
      -(2 ^ (64 * cb.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * cb.L_acc - 1) : Int))
    (hz_fit : ∀ i : Fin k, -(2 ^ (64 * cb.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * cb.L_z - 1) : Int))
    -- Stage 7: primalLiftVecCode (directly linked via `ml.z_ptr = mb.z_vec_ptr` & `cl.L_z = cb.L_z`!)
    {cl : LiftVecCfg} {ml : LiftVecMem} {retl : Nat}
    (hcl_t : cl.t = t) (hcl_k : cl.k = k) (hcl_Lz : cl.L_z = cb.L_z) (hml_z : ml.z_ptr = mb.z_vec_ptr)
    (hcl : cl.Valid) (hml : ml.Ok regions image cl) (hretl : 0x1000 + 4 * retl < 2 ^ 64)
    (hB_disj_b : CompRoundMem.Disj mb.z_vec_ptr (8 * (cb.k * cb.L_z)) ml.b_ptr (8 * (cl.t * cl.t * cl.L_B)))
    (hB_disj_s : CompRoundMem.Disj mb.scratch_ptr (8 * cb.scratchWords) ml.b_ptr (8 * (cl.t * cl.t * cl.L_B)))
    (hdescl_sb0 : ∀ idx < 10, ¬mb.ModRange cb (ml.desc_ptr + 8 * idx))
    (hdescl : ml.DescMatches cl sb0)
    (hB_mem : ∀ r : Fin t, ∀ j : Fin t, getS sb0 (ml.bEntry cl r.val j.val) cl.L_B = B_red r j)
    (hfit_v : ∀ r : Fin t, ∀ m' ≤ k,
      -(2 ^ (64 * cl.L_v - 1) : Int) ≤ (∑ j ∈ Finset.range m', if h : j < k then B_red r ⟨j, lt_of_lt_of_le h hkt⟩ * z_ex ⟨j, h⟩ else 0) ∧
      (∑ j ∈ Finset.range m', if h : j < k then B_red r ⟨j, lt_of_lt_of_le h hkt⟩ * z_ex ⟨j, h⟩ else 0) < (2 ^ (64 * cl.L_v - 1) : Int)) :
    let d := floorFactor (fun i : Fin k => (leading A_orig hkt) i i) τ
    ∃ sb1 : State,
      GuardedRunsLe regions image sb0 sb1 (triBacksubTotalCyc cb) (triBacksubTotalCyc cb) ∧
      sb1.pc = pcAt retb ∧ (∀ r, IsCalleeSaved r → sb1.getReg r = sb0.getReg r) ∧
      MemExcept sb0 sb1 (mb.ModRange cb) ∧
      (∀ i : Fin k, getS sb1 (mb.zVecEntry cb i.val) cb.L_z = z_ex i) ∧
      ∀ sl0 : State, sl0.mem = sb1.mem → sl0.pc = pcAt (base + primalOffPrimalLift) →
        sl0.getReg .x1 = pcAt retl → sl0.getReg .x10 = BitVec.ofNat 64 ml.desc_ptr →
        ∃ sl1 : State,
          GuardedRunsLe regions image sl0 sl1 (liftVecTotalCyc cl) (liftVecTotalCyc cl) ∧
          sl1.pc = pcAt retl ∧ (∀ r, IsCalleeSaved r → sl1.getReg r = sl0.getReg r) ∧
          MemExcept sl0 sl1 (ml.ModRange cl) ∧
          let w_rv64 : Fin t → ℤ := fun r => getS sl1 (ml.vEntry cl r.val) cl.L_v
          Z.det ≠ 0 ∧
          realVec w_rv64 = B *ᵥ realVec (U *ᵥ padVec hkt z_ex) ∧
          w_rv64 ≠ 0 ∧
          l2Norm (realVec w_rv64) ≤
            ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * α_sel * γ *
              rootDet |B.det| t := by
  intro d
  rw [primalPipelineCode_length] at hbase
  have hsl_b := primalSlice_triBacksub hslice
  have hsl_l := primalSlice_primalLift hslice
  clear hslice
  let z_nat : Nat → Int := fun i => if h : i < k then z_ex ⟨i, h⟩ else 0
  have hZii_pos : ∀ i < cb.k, 0 < getS sb0 (mb.zMatEntry cb i i) cb.L_Z := fun i hi => by
    have hik : i < k := by omega
    rw [hZ_mem ⟨i, hik⟩ ⟨i, hik⟩]; exact hZ_diag_pos ⟨i, hik⟩
  have hsol_b : ∀ i < cb.k, getS sb0 (mb.vEntry cb i) cb.L_v =
      ∑ j ∈ Finset.Ico i cb.k, getS sb0 (mb.zMatEntry cb i j) cb.L_Z * z_nat j := fun i hi => by
    have hik : i < k := by omega
    rw [hvZ_mem ⟨i, hik⟩, upperTriangular_mulVec_eq_Ico Z hZ_tri z_ex ⟨i, hik⟩, hcb_k]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := (Finset.mem_Ico.mp hj).2
    dsimp only [z_nat]; rw [dite_eq_left hjk, dite_eq_left hjk, hZ_mem ⟨i, hik⟩ ⟨j, hjk⟩]
  have hz_fit_b : ∀ i < cb.k, -(2 ^ (64 * cb.L_z - 1) : Int) ≤ z_nat i ∧ z_nat i < (2 ^ (64 * cb.L_z - 1) : Int) := fun i hi => by
    have hik : i < k := by omega
    dsimp only [z_nat]; rw [dite_eq_left hik]; exact hz_fit ⟨i, hik⟩
  obtain ⟨sb1, rb1, hpb1, hcsb1, hmemb1, hzb1⟩ :=
    triBacksub_spec hsl_b hcb hmb hdescb
      (by rw [triBacksubCode_length]; exact hbase_sub hbase (by decide)) hretb hpcb hrab hx10b
      hZii_pos hsol_b hfit_rhs hz_fit_b
  have hzb1' : ∀ i : Fin k, getS sb1 (mb.zVecEntry cb i.val) cb.L_z = z_ex i := fun i => by
    have h1 := hzb1 i.val (by omega); dsimp only [z_nat] at h1; rwa [dite_eq_left i.isLt] at h1
  obtain ⟨hZdet, hBne, hBnorm⟩ :=
    primal_hsvp_transfer_approx_prefix_upperTriangular_of_qr hk0 hkt B Q A_orig U hQ hU hfac
      htri_orig hpos_orig hg d (one_le_floorFactor _ τ) Z F_tot hs hγ hZ_eq hFtri hF hη havg hz_ne hshort
  refine ⟨sb1, rb1, hpb1, hcsb1, hmemb1, hzb1', fun sl0 hmem_sl0 hpcl hral hx10l => ?_⟩
  have hdesc_eq : ∀ idx < 10, rdW sl0 (ml.desc_ptr + 8 * idx) = rdW sb0 (ml.desc_ptr + 8 * idx) := fun idx hidx =>
    Eq.trans (by unfold rdW MachineState.getMem; rw [hmem_sl0])
      (hmemb1.rdW_eq (by have := hml.hdesc.lt_pow64; omega) (hdescl_sb0 idx hidx))
  have hdescl_sl0 : ml.DescMatches cl sl0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hdesc_eq 0 (by decide)).trans hdescl.1
    · exact (hdesc_eq 1 (by decide)).trans hdescl.2.1
    · exact (hdesc_eq 2 (by decide)).trans hdescl.2.2.1
    · exact (hdesc_eq 3 (by decide)).trans hdescl.2.2.2.1
    · exact (hdesc_eq 4 (by decide)).trans hdescl.2.2.2.2.1
    · exact (hdesc_eq 5 (by decide)).trans hdescl.2.2.2.2.2.1
    · exact (hdesc_eq 6 (by decide)).trans hdescl.2.2.2.2.2.2.1
    · exact (hdesc_eq 7 (by decide)).trans hdescl.2.2.2.2.2.2.2.1
    · exact (hdesc_eq 8 (by decide)).trans hdescl.2.2.2.2.2.2.2.2.1
    · exact (hdesc_eq 9 (by decide)).trans hdescl.2.2.2.2.2.2.2.2.2
  have hB_sl0 : ∀ r : Fin t, ∀ j : Fin t, getS sl0 (ml.bEntry cl r.val j.val) cl.L_B = B_red r j := fun r j => by
    have hrt : r.val * cl.t + j.val + 1 ≤ cl.t * cl.t := by
      have : (r.val + 1) * cl.t ≤ cl.t * cl.t := Nat.mul_le_mul_right cl.t (by omega)
      rw [Nat.succ_mul] at this; omega
    have hle : (r.val * cl.t + j.val) * cl.L_B + cl.L_B ≤ cl.t * cl.t * cl.L_B := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right cl.L_B hrt
    have h1 : getS sl0 (ml.bEntry cl r.val j.val) cl.L_B = getS sb0 (ml.bEntry cl r.val j.val) cl.L_B :=
      getS_congr_ptr fun w hw => Eq.trans (by unfold rdW MachineState.getMem; rw [hmem_sl0])
        (hmemb1.rdW_eq (by have := (hml.bEntry_buf (show r.val < cl.t by omega) (show j.val < cl.t by omega)).lt_pow64; omega) (by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases hB_disj_b with h | h <;> unfold LiftVecMem.bEntry at * <;> omega
          · rcases hB_disj_s with h | h <;> unfold LiftVecMem.bEntry at * <;> omega))
    exact h1.trans (hB_mem r j)
  have hz_sl0 : ∀ j : Fin k, getS sl0 (ml.zEntry cl j.val) cl.L_z = z_ex j := fun j => by
    have h1 : getS sl0 (ml.zEntry cl j.val) cl.L_z = getS sb1 (mb.zVecEntry cb j.val) cb.L_z := by
      rw [hcl_Lz]
      exact getS_congr_ptr fun w _ => by
        unfold rdW MachineState.getMem LiftVecMem.zEntry TriBacksubMem.zVecEntry
        rw [hmem_sl0, hml_z, hcl_Lz]
    exact h1.trans (hzb1' j)
  have hfit_v' : ∀ r < cl.t, ∀ m' ≤ cl.k,
      -(2 ^ (64 * cl.L_v - 1) : Int) ≤ (∑ j ∈ Finset.range m', getS sl0 (ml.bEntry cl r j) cl.L_B * getS sl0 (ml.zEntry cl j) cl.L_z) ∧
      (∑ j ∈ Finset.range m', getS sl0 (ml.bEntry cl r j) cl.L_B * getS sl0 (ml.zEntry cl j) cl.L_z) < (2 ^ (64 * cl.L_v - 1) : Int) := by
    intro r hr m' hm'
    have hrt : r < t := by omega
    have hsum : (∑ j ∈ Finset.range m', getS sl0 (ml.bEntry cl r j) cl.L_B * getS sl0 (ml.zEntry cl j) cl.L_z) =
        ∑ j ∈ Finset.range m', (if h : j < k then B_red ⟨r, hrt⟩ ⟨j, lt_of_lt_of_le h hkt⟩ * z_ex ⟨j, h⟩ else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := by have := Finset.mem_range.mp hj; omega
      rw [dite_eq_left hjk, hB_sl0 ⟨r, hrt⟩ ⟨j, lt_of_lt_of_le hjk hkt⟩, hz_sl0 ⟨j, hjk⟩]
    rw [hsum]; exact hfit_v ⟨r, hrt⟩ m' (by omega)
  obtain ⟨sl1, rl1, hpl1, hcsl1, hmeml1, hvl1⟩ :=
    primalLiftVec_spec hsl_l hcl hml hdescl_sl0
      (by rw [primalLiftVecCode_length]; exact hbase_sub hbase (by decide)) hretl hpcl hral hx10l hfit_v'
  have hw_eq : realVec (fun r : Fin t => getS sl1 (ml.vEntry cl r.val) cl.L_v) =
      B *ᵥ realVec (U *ᵥ padVec hkt z_ex) := by
    have h1 : realVec (fun r : Fin t => getS sl1 (ml.vEntry cl r.val) cl.L_v) =
        castIntMatrix B_red *ᵥ realVec (padVec hkt z_ex) := by
      refine primalLiftVec_eq_mulVec_pad hkt B_red z_ex _ fun r => ?_
      rw [hvl1 r.val (by omega), hcl_k]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [dite_eq_left hjk, hB_sl0 r ⟨j, lt_of_lt_of_le hjk hkt⟩, hz_sl0 ⟨j, hjk⟩]
    rw [h1, hBred, ← Matrix.mulVec_mulVec, ← castIntMatrix_mulVec]
  refine ⟨sl1, rl1, hpl1, hcsl1, hmeml1, hZdet, hw_eq, ?_, by rw [hw_eq]; exact hBnorm⟩
  intro hw0; apply hBne
  rw [← hw_eq, hw0]; ext i; simp only [realVec, Pi.zero_apply, Int.cast_zero]

/-- **Direct Drop-In Connection to `Compressor.Primal.primal_hsvp_transfer_floor_fp`:**
Combines `primalLiftVecCode` directly with `Compressor.Primal.primal_hsvp_transfer_floor_fp`
in the exact-rounding `compRoundZ s A_approx` setting: given any short `z ≠ 0` on
`compRoundZ s A_approx`, `primalLiftVecCode` computes `w_rv64` in `≤ liftVecTotalCyc cl`
cycles such that `w_rv64 ≠ 0` and `‖w_rv64‖₂` satisfies `primal_hsvp_transfer_floor_fp`! -/
theorem primal_rv64_hsvp_transfer_floor_fp_dropin
    {regions : MemoryRegions} {image : Image} {base : Nat}
    (hslice : SliceAt image base primalPipelineCode)
    (hbase : 0x1000 + 4 * (base + primalPipelineCode.length) < 2 ^ 64)
    {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t)
    (Q A_orig : Square t) (B_red : IntMatrix t)
    (hQ : Qᵀ * Q = 1) (hBfac : castIntMatrix B_red = Q * A_orig)
    (htri : A_orig.IsUpperTriangular) (hpos : ∀ i : Fin t, 0 < A_orig i i)
    (hg : prefixGeoMean (fun i => A_orig i i) k ≤ prefixGeoMean (fun i => A_orig i i) t)
    (τ : ℝ) (A_approx E_fp : Square k) {s γ η_round η_fp : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (htri_approx : A_approx.IsUpperTriangular) (hpos_approx : ∀ i, 0 < A_approx i i)
    (hfp : A_approx = (1 + E_fp) * diagonalFloor (leading A_orig hkt) τ)
    (hF : ‖action (compRoundF s A_approx)‖ ≤ η_round) (hE : ‖action E_fp‖ ≤ η_fp)
    (hη : η_round + η_fp + η_round * η_fp < 1)
    {z : Fin k → ℤ} (hz : z ≠ 0)
    (hshort : l2Norm (castIntMatrix (compRoundZ s A_approx) *ᵥ realVec z) ≤
      γ * rootDet |(castIntMatrix (compRoundZ s A_approx)).det| k)
    {cl : LiftVecCfg} {ml : LiftVecMem} {sl0 : State} {retl : Nat}
    (hcl_t : cl.t = t) (hcl_k : cl.k = k) (hcl : cl.Valid) (hml : ml.Ok regions image cl)
    (hdescl : ml.DescMatches cl sl0) (hretl : 0x1000 + 4 * retl < 2 ^ 64)
    (hpcl : sl0.pc = pcAt (base + primalOffPrimalLift)) (hral : sl0.getReg .x1 = pcAt retl)
    (hx10l : sl0.getReg .x10 = BitVec.ofNat 64 ml.desc_ptr)
    (hB_mem : ∀ r : Fin t, ∀ j : Fin t, getS sl0 (ml.bEntry cl r.val j.val) cl.L_B = B_red r j)
    (hz_mem : ∀ j : Fin k, getS sl0 (ml.zEntry cl j.val) cl.L_z = z j)
    (hfit_v : ∀ r < cl.t, ∀ m' ≤ cl.k,
      -(2 ^ (64 * cl.L_v - 1) : Int) ≤ (∑ j ∈ Finset.range m', getS sl0 (ml.bEntry cl r j) cl.L_B * getS sl0 (ml.zEntry cl j) cl.L_z) ∧
      (∑ j ∈ Finset.range m', getS sl0 (ml.bEntry cl r j) cl.L_B * getS sl0 (ml.zEntry cl j) cl.L_z) < (2 ^ (64 * cl.L_v - 1) : Int)) :
    let d := floorFactor (fun i : Fin k => (leading A_orig hkt) i i) τ
    let η := η_round + η_fp + η_round * η_fp
    ∃ sl1 : State,
      GuardedRunsLe regions image sl0 sl1 (liftVecTotalCyc cl) (liftVecTotalCyc cl) ∧
      sl1.pc = pcAt retl ∧ (∀ r, IsCalleeSaved r → sl1.getReg r = sl0.getReg r) ∧
      MemExcept sl0 sl1 (ml.ModRange cl) ∧
      let w_rv64 : Fin t → ℤ := fun r => getS sl1 (ml.vEntry cl r.val) cl.L_v
      (compRoundZ s A_approx).det ≠ 0 ∧
      w_rv64 ≠ 0 ∧
      l2Norm (realVec w_rv64) ≤
        ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ *
          rootDet |A_orig.det| t := by
  intro d η
  rw [primalPipelineCode_length] at hbase
  have hsl_l := primalSlice_primalLift hslice
  clear hslice
  obtain ⟨hZdet, hAne, hAnorm⟩ :=
    primal_hsvp_transfer_floor_fp hk0 hkt A_orig htri hpos hg τ A_approx E_fp hs hγ
      htri_approx hpos_approx hfp hF hE hη hz hshort
  obtain ⟨sl1, rl1, hpl1, hcsl1, hmeml1, hvl1⟩ :=
    primalLiftVec_spec hsl_l hcl hml hdescl
      (by rw [primalLiftVecCode_length]; exact hbase_sub hbase (by decide)) hretl hpcl hral hx10l hfit_v
  have hw_eq : realVec (fun r : Fin t => getS sl1 (ml.vEntry cl r.val) cl.L_v) =
      Q *ᵥ (A_orig *ᵥ realVec (padVec hkt z)) := by
    have h1 : realVec (fun r : Fin t => getS sl1 (ml.vEntry cl r.val) cl.L_v) =
        castIntMatrix B_red *ᵥ realVec (padVec hkt z) := by
      refine primalLiftVec_eq_mulVec_pad hkt B_red z _ fun r => ?_
      rw [hvl1 r.val (by omega), hcl_k]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [dite_eq_left hjk, hB_mem r ⟨j, lt_of_lt_of_le hjk hkt⟩, hz_mem ⟨j, hjk⟩]
    rw [h1, hBfac, Matrix.mulVec_mulVec]
  refine ⟨sl1, rl1, hpl1, hcsl1, hmeml1, hZdet, ?_, ?_⟩
  · intro hw0; apply hAne
    rw [← l2Norm_eq_zero_iff, ← orthogonal_l2Norm Q hQ, ← hw_eq, hw0]
    have : realVec (0 : Fin t → ℤ) = 0 := by ext i; simp only [realVec, Pi.zero_apply, Int.cast_zero]
    rw [this, l2Norm_eq_zero_iff]
  · rw [hw_eq, orthogonal_l2Norm Q hQ]; exact hAnorm

end Compressor.Primal
