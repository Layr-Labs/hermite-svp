import Submission.Compressor.Adapters.DualAMega
import Submission.Compressor.Adapters.DualBMega
import Submission.Compressor.Dual.Contract

/-!
# Dual Mode A + Mode B 2-Call `JALR` Mega-Wrapper Umbrella (`Compressor.Adapters.DualMega`)

Unified entry point exporting the complete 100%-relocatable, zero-stack,
`IsFullCalleeSaved`-preserving 2-call `JALR x0, ra, 0` Dual compression & lift suite (`#3`):
- **Mode A (Dual-to-Dual, ZERO matrix inversion, ZERO copy RAM on host `n × n` `MU`):**
  `dualACompressJalrCode` (`152`w in `1,173`w bundle), `dualALiftFromZJalrCode` (`21`w),
  `dualALiftFromVJalrCode` (`25`w in `223`w bundle), `dualAMegaBundleCode` (`1,396`w).
- **Mode B (Dual-to-Primal, on-the-fly `W * T = U` with compact `int16_t` `U`, ZERO copy RAM on `MU`):**
  `dualBCompressJalrCode` (`174`w in `1,504`w bundle), `dualBLiftFromZJalrCode` (`23`w in `158`w),
  `dualBLiftFromVJalrCode` (`46`w in `580`w bundle), `dualBMegaBundleCode` (`2,084`w).
- **Yukon `Challenge.lean` Bridges & End-to-End Dual HSVP Norm Transfer:**
  - `dualACompressJalr_yukon_bridge` & `dualBCompressJalr_yukon_bridge`
  - `dualALiftFromZJalr_hsvp_transfer` & `dualALiftFromVJalr_hsvp_transfer`
  - `dualBLiftFromZJalr_hsvp_transfer` & `dualBLiftFromVJalr_yukon_hsvp_transfer`
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Dual
open scoped Matrix

-- =====================================================================
-- Section 1: Yukon `Challenge.lean` Exact Payload Bridges (Mode A & Mode B)
-- =====================================================================

/-- **Yukon `Challenge.lean` Exact Payload Bridge for `dualACompressJalrCode`:**
Whenever `c.L_out = HermiteSVP.inputLimbs p`, the output written at `m.yukon_in_ptr` by
`dualACompressJalr_spec` matches `HermiteSVP.dimensionInputWord p Z_basis` word-for-word. -/
theorem dualACompressJalr_yukon_bridge {p k_out L_Z z_buf yukon_in_ptr : Nat} {sf : State}
    (hk_pos : 0 < k_out) (hkp : k_out ≤ p) (hp : p ≤ 1024)
    (hLZ_pos : 1 ≤ L_Z) (hLZ_le : L_Z ≤ HermiteSVP.inputLimbs p)
    (hhdr : rdW sf yukon_in_ptr = BitVec.ofNat 64 k_out)
    (hmat : ∀ i < k_out, ∀ j < k_out,
      getS sf (yukonOutEntry yukon_in_ptr k_out (HermiteSVP.inputLimbs p) i j) (HermiteSVP.inputLimbs p) =
        if i ≤ j then getS sf (yukonZEntry z_buf k_out L_Z i j) L_Z else 0)
    (hdiag : ∀ i : Fin k_out, getS sf (yukonZEntry z_buf k_out L_Z i.val i.val) L_Z ≠ 0)
    (hfit : ∀ i j : Fin k_out, i.val ≤ j.val →
      (getS sf (yukonZEntry z_buf k_out L_Z i.val j.val) L_Z).natAbs < 2 ^ HermiteSVP.riscvDimensionEntryBits p) :
    let L_out := HermiteSVP.inputLimbs p
    let Z_basis := upperTriBasisOfMem sf z_buf k_out L_Z
    Z_basis.IsUpperTriangular ∧
    HermiteSVP.RiscvDimensionInput p Z_basis ∧
    (∀ idx < 1 + k_out * k_out * L_out,
      rdW sf (yukon_in_ptr + 8 * idx) = HermiteSVP.dimensionInputWord p Z_basis idx) ∧
    (∀ i j : Fin k_out,
      HermiteSVP.decodeSigned L_out
        (fun w => rdW sf (yukonOutEntry yukon_in_ptr k_out L_out i.val j.val + 8 * w)) = Z_basis i j) :=
  primalCompressJalr_yukon_bridge hk_pos hkp hp hLZ_pos hLZ_le hhdr hmat hdiag hfit

/-- **Yukon `Challenge.lean` Exact Payload Bridge for `dualBCompressJalrCode`:**
Whenever `c.L_out = HermiteSVP.inputLimbs p`, the output written at `m.yukon_in_ptr` by
`dualBCompressJalr_spec` matches `HermiteSVP.dimensionInputWord p Z'_basis` word-for-word. -/
theorem dualBCompressJalr_yukon_bridge {p k_out L_Z z_buf yukon_in_ptr : Nat} {sf : State}
    (hk_pos : 0 < k_out) (hkp : k_out ≤ p) (hp : p ≤ 1024)
    (hLZ_pos : 1 ≤ L_Z) (hLZ_le : L_Z ≤ HermiteSVP.inputLimbs p)
    (hhdr : rdW sf yukon_in_ptr = BitVec.ofNat 64 k_out)
    (hmat : ∀ i < k_out, ∀ j < k_out,
      getS sf (yukonOutEntry yukon_in_ptr k_out (HermiteSVP.inputLimbs p) i j) (HermiteSVP.inputLimbs p) =
        if i ≤ j then getS sf (yukonZEntry z_buf k_out L_Z i j) L_Z else 0)
    (hdiag : ∀ i : Fin k_out, getS sf (yukonZEntry z_buf k_out L_Z i.val i.val) L_Z ≠ 0)
    (hfit : ∀ i j : Fin k_out, i.val ≤ j.val →
      (getS sf (yukonZEntry z_buf k_out L_Z i.val j.val) L_Z).natAbs < 2 ^ HermiteSVP.riscvDimensionEntryBits p) :
    let L_out := HermiteSVP.inputLimbs p
    let Z'_basis := upperTriBasisOfMem sf z_buf k_out L_Z
    Z'_basis.IsUpperTriangular ∧
    HermiteSVP.RiscvDimensionInput p Z'_basis ∧
    (∀ idx < 1 + k_out * k_out * L_out,
      rdW sf (yukon_in_ptr + 8 * idx) = HermiteSVP.dimensionInputWord p Z'_basis idx) ∧
    (∀ i j : Fin k_out,
      HermiteSVP.decodeSigned L_out
        (fun w => rdW sf (yukonOutEntry yukon_in_ptr k_out L_out i.val j.val + 8 * w)) = Z'_basis i j) :=
  primalCompressJalr_yukon_bridge hk_pos hkp hp hLZ_pos hLZ_le hhdr hmat hdiag hfit

-- =====================================================================
-- Section 2: Mode A & Mode B 2-Call `JALR` Dual HSVP Norm Transfers
-- =====================================================================

/-- **End-to-End Mode A Direct Lift (`dualALiftFromZJalrCode`) Dual HSVP Transfer:**
Connects `dualALiftFromZJalr_spec` (`y → (0_{s0}, y)`) directly into `modeA_full_dual_hsvp_transfer`. -/
theorem dualALiftFromZJalr_hsvp_transfer {regions : MemoryRegions} {image : Image}
    {base dst src s₀ t L : Nat} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualALiftFromZJalrCode) (ht : 0 < t) (hs₀ : s₀ < t)
    (hdst : BufOk regions image dst (t * L) true)
    (hsrc : BufOk regions image src ((t - s₀) * L) false)
    (hdisj : dst + 8 * (t * L) ≤ src ∨ src + 8 * ((t - s₀) * L) ≤ dst)
    (hLpos : 0 < L) (htL : t * L < 2 ^ 61)
    (hret : 0x1000 ≤ retPC.toNat ∧ retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dst) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 s₀) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 (t - s₀))
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L)
    (B Q A : Square t) (U_lll : IntMat t)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i : Fin t, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (A_approx Z E_fp F_round : Square (t - s₀)) {s η_fp η_round γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hApprox : A_approx = (1 + E_fp) * dualCapMatrix d (suffixBlock A s₀ hs₀.le))
    (hZ : Z = (1 + F_round) * (s • A_approx))
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFround : ‖action F_round‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (hy_nz : readVecS s0 src L (t - s₀) ≠ 0)
    (hshort : ‖action (Z⁻¹)ᵀ (intCoords (readVecS s0 src L (t - s₀)))‖ ≤ γ * rootDet |(Z⁻¹)ᵀ.det| (t - s₀)) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (9 + 6 * (s₀ * L) + 8 * ((t - s₀) * L))
        (11 + 6 * (s₀ * L) + 8 * ((t - s₀) * L)) ∧
      sf.pc = retPC ∧ (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sf dst (dst + 8 * (t * L)) ∧
      let η_tot := η_round + η_fp + η_round * η_fp
      let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS sf dst L t)))
      w_B ∈ dualLattice (realColumnLattice B) ∧ w_B ≠ 0 ∧
      ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ * rootDet |(B⁻¹)ᵀ.det| t := by
  obtain ⟨sf, r_tot, hpf, hfull, hmem, hvec⟩ :=
    dualALiftFromZJalr_spec hslice hs₀.le hdst hsrc hdisj hLpos htL hret hpc hra hx10 hx11 hx12 hx13 hx14
  refine ⟨sf, r_tot, hpf, hfull, hmem, ?_⟩
  rw [hvec]
  exact modeA_full_dual_hsvp_transfer ht B Q A U_lll hQ hUlll hfac htri hpos hs₀ hcovol
    d hd_pos hd_le A_approx Z E_fp F_round hs hγ hApprox hZ hEfp hFround hη_tot
    (readVecS s0 src L (t - s₀)) hy_nz hshort

/-- **End-to-End Mode A Ambient Lift (`dualALiftFromVJalrCode`) Dual HSVP Transfer:**
Connects single-call `dualALiftFromVJalr_spec` (`y_pad = (0_{s0}, Zᵀ u)`) directly into `modeA_full_dual_hsvp_transfer`. -/
theorem dualALiftFromVJalr_hsvp_transfer {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : DualALiftFromVCfg} {m : DualALiftFromVMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualALiftBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualALiftBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hZ_tri : (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k_out).IsUpperTriangular)
    (hno_ovf : ∀ j : Fin c.k_out,
      -(2 ^ (64 * (2 * c.L_Z) - 1) : Int) ≤ ((readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k_out)ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z c.k_out) j ∧
      ((readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k_out)ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z c.k_out) j < (2 ^ (64 * (2 * c.L_Z) - 1) : Int))
    (B Q A : Square c.t_tot) (U_lll : IntMat c.t_tot)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i : Fin c.t_tot, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) c.s0_pad ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (c.t_tot - c.s0_pad) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (A_approx E_fp F_round : Square (c.t_tot - c.s0_pad)) {s η_fp η_round γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hApprox : A_approx = (1 + E_fp) * dualCapMatrix d (suffixBlock A c.s0_pad (show c.s0_pad ≤ c.t_tot by unfold DualALiftFromVCfg.t_tot; omega)))
    (hZ_mat : castBasis (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z (c.t_tot - c.s0_pad)) = (1 + F_round) * (s • A_approx))
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFround : ‖action F_round‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (hy_nz : (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z (c.t_tot - c.s0_pad))ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z (c.t_tot - c.s0_pad) ≠ 0)
    (hshort : ‖action ((castBasis (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z (c.t_tot - c.s0_pad)))⁻¹)ᵀ
      (intCoords ((readRowMajorIntMat s0 m.z_mat_ptr c.L_Z (c.t_tot - c.s0_pad))ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z (c.t_tot - c.s0_pad)))‖ ≤
      γ * rootDet |((castBasis (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z (c.t_tot - c.s0_pad)))⁻¹)ᵀ.det| (c.t_tot - c.s0_pad)) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (dualALiftFromVJalrCyc c) (dualALiftFromVJalrCyc c) ∧
      sf.pc = retPC ∧ (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      let η_tot := η_round + η_fp + η_round * η_fp
      let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS sf m.y_pad_ptr (2 * c.L_Z) c.t_tot)))
      w_B ∈ dualLattice (realColumnLattice B) ∧ w_B ≠ 0 ∧
      ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (c.t_tot - c.s0_pad) * γ * rootDet |(B⁻¹)ᵀ.det| c.t_tot := by
  obtain ⟨sf, r_tot, hpf, hfull, hmod, _, hpad⟩ :=
    dualALiftFromVJalr_spec hslice hc hm hdesc hbase hpc hra halign hx10 hZ_tri hno_ovf
  have ht_pos : 0 < c.t_tot := by unfold DualALiftFromVCfg.t_tot; have := hc.hk_pos; omega
  have hs0_lt : c.s0_pad < c.t_tot := by unfold DualALiftFromVCfg.t_tot; have := hc.hk_pos; omega
  have hk_eq : c.t_tot - c.s0_pad = c.k_out := by unfold DualALiftFromVCfg.t_tot; omega
  refine ⟨sf, r_tot, hpf, hfull, hmod, ?_⟩
  rw [hpad]
  have hy_eq : ∀ {k₁ k₂ : Nat} (heq : k₁ = k₂),
      (fun i : Fin k₁ => ((readRowMajorIntMat s0 m.z_mat_ptr c.L_Z k₂)ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z k₂) ⟨i.val, by omega⟩) =
      (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z k₁)ᵀ *ᵥ readVecS s0 m.u_ptr c.L_Z k₁ := by
    rintro k₁ _ rfl; rfl
  rw [hy_eq hk_eq]
  exact modeA_full_dual_hsvp_transfer ht_pos B Q A U_lll hQ hUlll hfac htri hpos hs0_lt hcovol
    d hd_pos hd_le A_approx (castBasis (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z (c.t_tot - c.s0_pad)))
    E_fp F_round hs hγ hApprox hZ_mat hEfp hFround hη_tot _ hy_nz hshort

/-- **End-to-End Mode B Direct-`z` Lift (`dualBLiftFromZJalrCode`) Dual HSVP Transfer:**
Connects single-call `dualBLiftFromZJalr_spec` (`y_pad = (0_{s0}, P(U z))`) directly into `modeB_full_dual_hsvp_transfer`. -/
theorem dualBLiftFromZJalr_hsvp_transfer {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : DualBLiftFromZCfg} {m : DualBLiftFromZMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualBLiftZBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualBLiftZBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hno_ovf : ∀ r : Fin c.k_out,
      -(2 ^ (64 * c.L_z - 1) : Int) ≤ ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ (readVecS s0 m.z_ptr c.L_z c.k_out)) r ∧
      ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ (readVecS s0 m.z_ptr c.L_z c.k_out)) r < (2 ^ (64 * c.L_z - 1) : Int))
    (B Q A : Square c.t_tot) (U_lll : IntMat c.t_tot)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i : Fin c.t_tot, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) c.s0_pad ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (c.t_tot - c.s0_pad) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (D'_hat Z' E_fp F_eff : Square (c.t_tot - c.s0_pad)) {s η_fp η_round γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hDhat : D'_hat = (1 + E_fp) * (reversedDual (dualCapMatrix d (suffixBlock A c.s0_pad (show c.s0_pad ≤ c.t_tot by unfold DualBLiftFromZCfg.t_tot; omega))) *
      castBasis (readUnitUpperH16Mat s0 m.U_ptr (c.t_tot - c.s0_pad))))
    (hZ'_fact : Z' = (1 + F_eff) * (s • D'_hat))
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFeff : ‖action F_eff‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (hz_nz : readVecS s0 m.z_ptr c.L_z (c.t_tot - c.s0_pad) ≠ 0)
    (hshort : ‖action Z' (intCoords (readVecS s0 m.z_ptr c.L_z (c.t_tot - c.s0_pad)))‖ ≤ γ * rootDet |Z'.det| (c.t_tot - c.s0_pad)) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (dualBLiftFromZJalrCyc c) (dualBLiftFromZJalrCyc c) ∧
      sf.pc = retPC ∧ (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      let η_tot := η_round + η_fp + η_round * η_fp
      let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS sf m.y_pad_ptr c.L_z c.t_tot)))
      revVec ((readUnitUpperH16Mat s0 m.U_ptr (c.t_tot - c.s0_pad)) *ᵥ readVecS s0 m.z_ptr c.L_z (c.t_tot - c.s0_pad)) ≠ 0 ∧
      w_B ∈ dualLattice (realColumnLattice B) ∧ w_B ≠ 0 ∧
      ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (c.t_tot - c.s0_pad) * γ * rootDet |(B⁻¹)ᵀ.det| c.t_tot := by
  obtain ⟨sf, r_tot, hpf, hfull, hmod, _, hpad⟩ :=
    dualBLiftFromZJalr_spec hslice hc hm hdesc hbase hpc hra halign hx10 hno_ovf
  have ht_pos : 0 < c.t_tot := by unfold DualBLiftFromZCfg.t_tot; have := hc.hk_pos; omega
  have hs0_lt : c.s0_pad < c.t_tot := by unfold DualBLiftFromZCfg.t_tot; have := hc.hk_pos; omega
  have hk_eq : c.t_tot - c.s0_pad = c.k_out := by unfold DualBLiftFromZCfg.t_tot; omega
  have hUdet : |(readUnitUpperH16Mat s0 m.U_ptr (c.t_tot - c.s0_pad)).det| = 1 := by
    rw [readUnitUpperH16Mat_det]; decide
  refine ⟨sf, r_tot, hpf, hfull, hmod, ?_⟩
  rw [hpad]
  have hy_eq : ∀ {k₁ k₂ : Nat} (heq : k₁ = k₂),
      (fun i : Fin k₁ => revVec ((readUnitUpperH16Mat s0 m.U_ptr k₂) *ᵥ readVecS s0 m.z_ptr c.L_z k₂) ⟨i.val, by omega⟩) =
      revVec ((readUnitUpperH16Mat s0 m.U_ptr k₁) *ᵥ readVecS s0 m.z_ptr c.L_z k₁) := by
    rintro k₁ _ rfl; rfl
  rw [hy_eq hk_eq]
  exact modeB_full_dual_hsvp_transfer ht_pos B Q A U_lll hQ hUlll hfac htri hpos hs0_lt hcovol
    d hd_pos hd_le (readUnitUpperH16Mat s0 m.U_ptr (c.t_tot - c.s0_pad)) hUdet
    D'_hat Z' E_fp F_eff hs hγ hDhat hZ'_fact hEfp hFeff hη_tot
    (readVecS s0 m.z_ptr c.L_z (c.t_tot - c.s0_pad)) hz_nz hshort

/-- **End-to-End Yukon `output_bytes` → Single-Call `dualBLiftFromVJalrCode` → Dual HSVP Transfer:**
Reads Yukon's primal short vector `v = Z' z` zero-copy from `Challenge.lean`'s `output_bytes` buffer,
runs `triBacksub → dualLiftModeB → dualZeroPad` in one `JALR` call, and proves the full Dual Mode B
HSVP norm transfer in the ambient dual lattice `L(B)*`! -/
theorem dualBLiftFromVJalr_yukon_hsvp_transfer {regions : MemoryRegions} {image : Image}
    {base p a b : Nat} {c : DualBLiftFromVCfg} {m : DualBLiftFromVMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualBLiftBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualBLiftBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hv_ptr : m.v_in_ptr = HermiteSVP.riscvDimensionOutputBase p c.k_out)
    (hLv : c.L_v_in = HermiteSVP.outputLimbs p a b)
    (Z'_basis : IntMat c.k_out) (hZ_tri : Z'_basis.IsUpperTriangular)
    (hZ_mem : ∀ i j : Fin c.k_out, i.val ≤ j.val →
      getS s0 (m.z_mat_ptr + 8 * ((i.val * c.k_out + j.val) * c.L_Z)) c.L_Z = Z'_basis i j)
    (hZii_pos : ∀ i : Fin c.k_out, 0 < Z'_basis i i)
    (hshort_yukon : HermiteSVP.HermiteShortVector a b Z'_basis
      (HermiteSVP.riscvDimensionOutput p c.k_out a b s0))
    (hfit_lift : ∀ z_ex : Nat → Int,
      (∀ i < c.k_out, getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in =
        ∑ j ∈ Finset.Ico i c.k_out, getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + j) * c.L_Z)) c.L_Z * z_ex j) →
      (∀ i < c.k_out, ∀ m' ≤ c.k_out - (i + 1),
        let rem := getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in -
          ∑ t ∈ Finset.range m', getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + (i + 1 + t)) * c.L_Z)) c.L_Z * z_ex (i + 1 + t);
        -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int)) ∧
      (∀ i < c.k_out, -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * c.L_z - 1) : Int)) ∧
      (∀ r : Fin c.k_out,
        let z_vec : Fin c.k_out → Int := fun i => z_ex i.val;
        -(2 ^ (64 * c.L_z - 1) : Int) ≤ ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ z_vec) r ∧
        ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ z_vec) r < (2 ^ (64 * c.L_z - 1) : Int)))
    (B Q A : Square c.t_tot) (U_lll : IntMat c.t_tot)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i : Fin c.t_tot, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) c.s0_pad ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (c.t_tot - c.s0_pad) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (D'_hat E_fp F_eff : Square (c.t_tot - c.s0_pad)) {s η_fp η_round γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hDhat : D'_hat = (1 + E_fp) * (reversedDual (dualCapMatrix d (suffixBlock A c.s0_pad (show c.s0_pad ≤ c.t_tot by unfold DualBLiftFromVCfg.t_tot; omega))) *
      castBasis (readUnitUpperH16Mat s0 m.U_ptr (c.t_tot - c.s0_pad))))
    (hZ'_fact : castBasis (Matrix.of fun i j : Fin (c.t_tot - c.s0_pad) => Z'_basis ⟨i.val, by have hi := i.isLt; unfold DualBLiftFromVCfg.t_tot at hi; omega⟩ ⟨j.val, by have hj := j.isLt; unfold DualBLiftFromVCfg.t_tot at hj; omega⟩) =
      (1 + F_eff) * (s • D'_hat))
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFeff : ‖action F_eff‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (hshort_l2 : ∀ z : Fin c.k_out → ℤ,
      (∀ i : Fin c.k_out, ∑ j : Fin c.k_out, Z'_basis i j * z j = HermiteSVP.riscvDimensionOutput p c.k_out a b s0 i) →
      ‖action (castBasis (Matrix.of fun i j : Fin (c.t_tot - c.s0_pad) => Z'_basis ⟨i.val, by have hi := i.isLt; unfold DualBLiftFromVCfg.t_tot at hi; omega⟩ ⟨j.val, by have hj := j.isLt; unfold DualBLiftFromVCfg.t_tot at hj; omega⟩))
        (intCoords (fun i : Fin (c.t_tot - c.s0_pad) => z ⟨i.val, by have hi := i.isLt; unfold DualBLiftFromVCfg.t_tot at hi; omega⟩))‖ ≤
        γ * rootDet |(castBasis (Matrix.of fun i j : Fin (c.t_tot - c.s0_pad) => Z'_basis ⟨i.val, by have hi := i.isLt; unfold DualBLiftFromVCfg.t_tot at hi; omega⟩ ⟨j.val, by have hj := j.isLt; unfold DualBLiftFromVCfg.t_tot at hj; omega⟩)).det| (c.t_tot - c.s0_pad)) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (dualBLiftFromVJalrCyc c) (dualBLiftFromVJalrCyc c) ∧
      sf.pc = retPC ∧ (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      let η_tot := η_round + η_fp + η_round * η_fp
      let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS sf m.y_pad_ptr c.L_z c.t_tot)))
      w_B ∈ dualLattice (realColumnLattice B) ∧ w_B ≠ 0 ∧
      ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (c.t_tot - c.s0_pad) * γ * rootDet |(B⁻¹)ᵀ.det| c.t_tot := by
  let tbM : Compressor.Primal.TriBacksubMem := { desc_ptr := m.subDescPtr, z_mat_ptr := m.z_mat_ptr, v_ptr := m.v_in_ptr, z_vec_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
  obtain ⟨hread, hbr⟩ := yukonOutputRead_bridge (c := c.tbCfg) (m := tbM) (sZ := s0) (state := s0) hv_ptr hLv Z'_basis hZ_tri hZ_mem
  obtain ⟨z_ex, ⟨i_nz, hi_nz, hz_nz⟩, hsol⟩ := hbr hshort_yukon
  dsimp only [Compressor.Primal.TriBacksubMem.vEntry, Compressor.Primal.TriBacksubMem.zMatEntry, tbM, DualBLiftFromVCfg.tbCfg] at hread hsol hi_nz
  obtain ⟨hfit_rhs, hz_fit, hno_ovf⟩ := hfit_lift z_ex hsol
  obtain ⟨sf, r_tot, hpf, hfull, hmod, _, hpad⟩ :=
    dualBLiftFromVJalr_spec hslice hc hm hdesc hbase hpc hra halign hx10
      (fun i hi => by rw [hZ_mem ⟨i, hi⟩ ⟨i, hi⟩ le_rfl]; exact hZii_pos ⟨i, hi⟩)
      hsol hfit_rhs hz_fit hno_ovf
  have hk_pos : 1 ≤ c.k_out := hc.htb.hk_pos
  have ht_pos : 0 < c.t_tot := by unfold DualBLiftFromVCfg.t_tot; omega
  have hs0_lt : c.s0_pad < c.t_tot := by unfold DualBLiftFromVCfg.t_tot; omega
  have hk_eq : c.t_tot - c.s0_pad = c.k_out := by unfold DualBLiftFromVCfg.t_tot; omega
  let z_fin : Fin c.k_out → ℤ := fun j => z_ex j.val
  have hlin_z : ∀ i : Fin c.k_out, ∑ j : Fin c.k_out, Z'_basis i j * z_fin j = HermiteSVP.riscvDimensionOutput p c.k_out a b s0 i := by
    intro i
    rw [← hread i, hsol i.val i.isLt]
    have hfin : (∑ j : Fin c.k_out, Z'_basis i j * z_fin j) =
        ∑ j ∈ Finset.range c.k_out, if hj : j < c.k_out then Z'_basis i ⟨j, hj⟩ * z_ex j else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp only [j.isLt, ↓reduceDIte, z_fin]
    rw [hfin]
    rw [← Finset.sum_subset (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)]
    · exact Finset.sum_congr rfl fun j hj => by
        have ⟨hij, hjk⟩ := Finset.mem_Ico.mp hj
        simp only [hjk, ↓reduceDIte]; rw [hZ_mem i ⟨j, hjk⟩ hij]
    · intro j hj hnot
      have hjk : j < c.k_out := Finset.mem_range.mp hj
      have hlt : j < i.val := by simp only [Finset.mem_Ico, not_and_or, not_le] at hnot; omega
      simp only [hjk, ↓reduceDIte]; rw [hZ_tri (show (⟨j, hjk⟩ : Fin c.k_out) < i from hlt), zero_mul]
  let z_sub : Fin (c.t_tot - c.s0_pad) → ℤ := fun i => z_fin ⟨i.val, by have hi := i.isLt; unfold DualBLiftFromVCfg.t_tot at hi; omega⟩
  have hz_sub_ne : z_sub ≠ 0 := fun h0 => hz_nz (congrFun h0 ⟨i_nz, by omega⟩)
  have hUdet : |(readUnitUpperH16Mat s0 m.U_ptr (c.t_tot - c.s0_pad)).det| = 1 := by
    rw [readUnitUpperH16Mat_det]; decide
  have ⟨_, hw_mem, hw_ne, hw_le⟩ :=
    modeB_full_dual_hsvp_transfer ht_pos B Q A U_lll hQ hUlll hfac htri hpos hs0_lt hcovol
      d hd_pos hd_le (readUnitUpperH16Mat s0 m.U_ptr (c.t_tot - c.s0_pad)) hUdet
      D'_hat _ E_fp F_eff hs hγ hDhat hZ'_fact hEfp hFeff hη_tot z_sub hz_sub_ne (hshort_l2 z_fin hlin_z)
  refine ⟨sf, r_tot, hpf, hfull, hmod, ?_⟩
  rw [hpad]
  have hy_eq : ∀ {k₁ k₂ : Nat} (heq : k₁ = k₂),
      (fun i : Fin k₁ => revVec ((readUnitUpperH16Mat s0 m.U_ptr k₂) *ᵥ (fun j : Fin k₂ => z_ex j.val)) ⟨i.val, by omega⟩) =
      revVec ((readUnitUpperH16Mat s0 m.U_ptr k₁) *ᵥ (fun j : Fin k₁ => z_ex j.val)) := by
    rintro k₁ _ rfl; rfl
  rw [hy_eq hk_eq]
  exact ⟨hw_mem, hw_ne, hw_le⟩

end Compressor.Adapters
