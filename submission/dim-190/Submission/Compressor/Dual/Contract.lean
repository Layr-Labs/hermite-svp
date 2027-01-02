import Submission.Compressor.Dual.ModeA
import Submission.Compressor.Dual.ModeB

/-!
# Project 2: Dual Basis Compression — Master Relocatable RV64IM Contract (`Compressor.Dual.Contract`)

Top-level verification contract exporting all three 100%-relocatable RV64IM modes for
**Dual Basis Compression** over abstract `(regions : MemoryRegions)`, `(image : Image)`,
and `(base : Nat)` via `Compressor.Common.SliceAt`:

1. **Relocatable Assembly & Code Inventory:**
   - **Mode A (Dual-to-Dual, ZERO matrix inversion)**: `modeACodeBundle` = **1,198 instructions**
     (4,792 bytes), reusing shared `Compressor.Primal.compRoundTriCode` (365 instrs).
   - **Mode B (Dual-to-Primal, on-the-fly size-reduced `W * T_hat = U`)**: `modeBCodeBundle` =
     **1,414 instructions** (5,656 bytes), keeping `|T_hat_ij| ≤ 1/2` and compact `int16_t`
     `U ∈ SL_k(ℤ)` (`|U_ij| ≤ ceil(k/4) + 1`), ZERO `(3/2)^k` blowup, exact division-free
     `y = P (U z)` lift via 1-cycle `LH`.
   - **Mode C (Self-Dual trichotomy selector)**: `modeCSelectCode` = **142 instructions**
     (568 bytes), deciding `(k_pref = t ∧ s₀ = 0)` vs disjoint split `k_pref ≤ s₀` in
     `≤ 57 + t * (730 + 7 * L)` cycles and `8 * (t + 8)` bytes scratch.

2. **Verified End-to-End Contracts:**
   - `dual_select_and_cap_contract`: RV64IM `dualSelectSuffixCode` (114 instrs) + quantized
     max-covolume spread transfer (`dualSelectSuffix_spread_transfer` → `max_suffix_spread_of_isMax`)
     + optional `dualCapClampCode` (28 instrs) matching `dualCapMatrix`.
   - `modeA_dual_to_dual_contract`: relocatable `SliceAt` assembly + Mode A prep stages
     (`modeA_rv64_prep_stages_spec`) + shared `compRoundTriCode` + direct zero-padded lift
     (`modeA_rv64_full_dual_hsvp_transfer`) and ambient `Zᵀ u` lift
     (`modeA_rv64_matvec_lift_transfer`).
   - `modeB_dual_to_primal_contract`: relocatable `SliceAt` assembly + Mode B on-the-fly
     `W * T_hat = U` & reversed reciprocal scaling (`modeB_rv64_wtu_and_scale_spec` →
     `modeB_exact_backward_perturbation`) + shared `compRoundTriCode` + exact `y = P (U z)`
     and `(0_{s₀}, y)` dual lift (`modeB_rv64_full_dual_hsvp_transfer`).
   - `modeC_self_dual_contract` & `modeC_simultaneous_primal_dual_transfer`: RV64IM
     `modeCSelectCode` exact Self-Dual Trichotomy + sharpened simultaneous primal & dual
     HSVP transfer for a single compressed basis `Z` when `k_pref = t ∧ s₀ = 0`.
   - `dual_reference_metrics`: concrete verified instruction counts, code sizes, compact
     `int16_t` `U` table footprints (`k = 16, 32, 64, 128`), and non-vacuous `WtuCfg.Valid`
     / `ScaleCfg.Valid` parameter witnesses.
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Matrix

-- =====================================================================
-- Section 1: Relocatable Code Inventory & `encodeProgram` Assembly
-- =====================================================================

theorem modeCSelectCode_length : modeCSelectCode.length = 142 := by
  simp only [modeCSelectCode, List.length_append]
  decide

/-- Cycle upper bound for `modeCSelectCode` (142 instrs). -/
def modeCSelectCyc (t L : Nat) : Nat := 57 + t * (730 + 7 * L)

/-- Scratch buffer footprint (in bytes) for `modeCSelectCode` (`logBuf[t]` + `regSave[8]`). -/
def modeCSelectWorkBytes (t : Nat) : Nat := 8 * (t + 8)

/-- Relocatable Mode A `ModeASlices` from ANY `image` carrying `encodeProgram modeACodeBundle`
at arbitrary instruction index `base` (`base + 1198 ≤ 2 ^ 40`). -/
theorem modeA_slices_of_code_slice {image : Image} {base : Nat}
    (hbound : base + modeACodeBundle.length ≤ 2 ^ 40)
    (hmatch : ∀ k, (hk : k < modeACodeBundle.length) →
      image.code[base + k]? = some (encodeInstr modeACodeBundle[k])) :
    ModeASlices image (ModeABases.fromBundle base) :=
  ModeASlices.ofBundle (sliceAt_of_code_slice hbound modeACodeBundle_encodable hmatch)

/-- Standalone zero-based Mode A image built via `encodeProgram modeACodeBundle`. -/
theorem modeA_slices_of_encodeProgram (data : List Byte) :
    ModeASlices { code := encodeProgram modeACodeBundle, data := data }
      (ModeABases.fromBundle 0) :=
  ModeASlices.ofBundle (sliceAt_of_encodeProgram (data := data)
    (by rw [modeACodeBundle_length]; decide) modeACodeBundle_encodable)

/-- Relocatable Mode B `ModeBSlices` from ANY `image` carrying `encodeProgram modeBCodeBundle`
at arbitrary instruction index `base` (`base + 1414 ≤ 2 ^ 40`). -/
theorem modeB_slices_of_code_slice {image : Image} {base : Nat}
    (hbound : base + modeBCodeBundle.length ≤ 2 ^ 40)
    (hmatch : ∀ k, (hk : k < modeBCodeBundle.length) →
      image.code[base + k]? = some (encodeInstr modeBCodeBundle[k])) :
    ModeBSlices image (ModeBBases.fromBundle base) :=
  ModeBSlices.ofBundle (sliceAt_of_code_slice hbound modeBCodeBundle_encodable hmatch)

/-- Standalone zero-based Mode B image built via `encodeProgram modeBCodeBundle`. -/
theorem modeB_slices_of_encodeProgram (data : List Byte) :
    ModeBSlices { code := encodeProgram modeBCodeBundle, data := data }
      (ModeBBases.fromBundle 0) :=
  ModeBSlices.ofBundle (sliceAt_of_encodeProgram (data := data)
    (by rw [modeBCodeBundle_length]; decide) modeBCodeBundle_encodable)

/-- Relocatable Mode C `SliceAt` from ANY `image` carrying `encodeProgram modeCSelectCode`
at arbitrary instruction index `base` (`base + 142 ≤ 2 ^ 40`). -/
theorem modeC_slice_of_code_slice {image : Image} {base : Nat}
    (hbound : base + modeCSelectCode.length ≤ 2 ^ 40)
    (hmatch : ∀ k, (hk : k < modeCSelectCode.length) →
      image.code[base + k]? = some (encodeInstr modeCSelectCode[k])) :
    SliceAt image base modeCSelectCode :=
  sliceAt_of_code_slice hbound modeCSelectCode_encodable hmatch

/-- Standalone zero-based Mode C image built via `encodeProgram modeCSelectCode`. -/
theorem modeC_slice_of_encodeProgram (data : List Byte) :
    SliceAt { code := encodeProgram modeCSelectCode, data := data } 0 modeCSelectCode :=
  sliceAt_of_encodeProgram (data := data)
    (by rw [modeCSelectCode_length]; decide) modeCSelectCode_encodable

-- =====================================================================
-- Section 2: Suffix Selection + Dual Diagonal Capping Contract
-- =====================================================================

/-- **Relocatable RV64IM Max-Covolume Suffix Selection + Spread Transfer + Dual Diagonal Capping:**
Executes `dualSelectSuffixCode` (114 instrs) on squared diagonals `D[0..t-1]`, transfers
the quantized max-suffix optimality to true diagonals `r_i = √(D_i / 2^P)` via
`dualSelectSuffix_spread_transfer` (`max_suffix_spread_of_isMax`), and executes optional
`dualCapClampCode` (28 instrs) clamping suffix entries to `min(R[i], tau)`, matching
`Compressor.Dual.dualCapMatrix` identically! -/
theorem dual_select_and_cap_contract {regions : MemoryRegions} {image : Image}
    {baseSel baseCap D_ptr L t logBuf regSave retSel : Nat} {s : State}
    (hslSel : SliceAt image baseSel dualSelectSuffixCode)
    (hslCap : SliceAt image baseCap dualCapClampCode)
    (hD : BufOk regions image D_ptr (t * L) false)
    (hlog : BufOk regions image logBuf t true)
    (hsave : BufOk regions image regSave 8 true)
    (hdisj_DL : D_ptr + 8 * (t * L) ≤ logBuf ∨ logBuf + 8 * t ≤ D_ptr)
    (hdisj_DS : D_ptr + 8 * (t * L) ≤ regSave ∨ regSave + 64 ≤ D_ptr)
    (hdisj_LS : logBuf + 8 * t ≤ regSave ∨ regSave + 64 ≤ logBuf)
    (htpos : 0 < t) (hL : L < 2 ^ 28) (ht : t < 2 ^ 20)
    (hprod_lt : t * t * (64 * L * 2 ^ 24) < 2 ^ 64)
    (hDpos : ∀ i, i < t → 0 < getU s (D_ptr + 8 * L * i) L)
    (hretSel : 0x1000 + 4 * retSel < 2 ^ 64) (hbSel : 0x1000 + 4 * (baseSel + 28) < 2 ^ 64)
    (hpc : s.pc = pcAt baseSel) (hra : s.getReg .x1 = pcAt retSel)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 logBuf)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 regSave)
    (P : Nat) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : Nat), i + 1 < t →
      Real.sqrt ((getU s (D_ptr + 8 * L * i) L : ℝ) / ((2 : ℝ) ^ P)) ≤
        q * Real.sqrt ((getU s (D_ptr + 8 * L * (i + 1)) L : ℝ) / ((2 : ℝ) ^ P))) :
    let δ : ℝ := 1 / ((2 ^ 25 : Nat) : ℝ) + 1 / ((2 ^ 61 : Nat) : ℝ)
    let r : Fin t → ℝ := fun i => Real.sqrt ((getU s (D_ptr + 8 * L * i.val) L : ℝ) / ((2 : ℝ) ^ P))
    ∃ (s' : State) (s₀ : Nat),
      GuardedRunsLe regions image s s' (40 + t * (664 + 7 * L)) (40 + t * (716 + 7 * L)) ∧
      s'.pc = pcAt retSel ∧
      MemOnlyIn2 s s' logBuf (logBuf + 8 * t) regSave (regSave + 64) ∧
      (∀ reg, IsCalleeSaved reg → s'.getReg reg = s.getReg reg) ∧
      s₀ < t ∧
      s'.getReg .x10 = BitVec.ofNat 64 s₀ ∧
      s'.getReg .x11 = BitVec.ofNat 64 (t - s₀) ∧
      dualSuffixScale r s₀ ≤ (2 : ℝ) ^ δ * dualSuffixScale r 0 ∧
      (∀ a b : Fin t, s₀ ≤ a.val → s₀ ≤ b.val →
        r a / r b ≤ (2 : ℝ) ^ δ * ((2 : ℝ) ^ δ * q) ^ (t - s₀ - 1)) ∧
      -- Optional Dual Diagonal Capping clamp on the selected suffix of length `k = t - s₀`
      (∀ {R_ptr tau_ptr L_c retCap : Nat} {sc : State},
        BufOk regions image R_ptr ((t - s₀) * L_c) true →
        BufOk regions image tau_ptr L_c false →
        (R_ptr + 8 * ((t - s₀) * L_c) ≤ tau_ptr ∨ tau_ptr + 8 * L_c ≤ R_ptr) →
        L_c < 2 ^ 28 → 0x1000 + 4 * retCap < 2 ^ 64 →
        sc.pc = pcAt baseCap → sc.getReg .x1 = pcAt retCap →
        sc.getReg .x10 = BitVec.ofNat 64 R_ptr → sc.getReg .x11 = BitVec.ofNat 64 tau_ptr →
        sc.getReg .x12 = BitVec.ofNat 64 (t - s₀) → sc.getReg .x13 = BitVec.ofNat 64 L_c →
        ∃ sc' : State,
          GuardedRunsLe regions image sc sc'
            (5 + (t - s₀) * (17 + 18 * L_c)) (5 + (t - s₀) * (17 + 18 * L_c)) ∧
          sc'.pc = pcAt retCap ∧
          (∀ reg, IsCalleeSaved reg → sc'.getReg reg = sc.getReg reg) ∧
          MemOnlyIn sc sc' R_ptr (R_ptr + 8 * ((t - s₀) * L_c)) ∧
          (∀ i < t - s₀, getU sc' (R_ptr + 8 * L_c * i) L_c =
            min (getU sc (R_ptr + 8 * L_c * i) L_c) (getU sc tau_ptr L_c))) := by
  intro δ r
  obtain ⟨s', s₀, hrun, hpc', hmem', hcs', hs₀_lt, hx10', hx11', hmax, _⟩ :=
    dualSelectSuffix_spec hslSel hD hlog hsave hdisj_DL hdisj_DS hdisj_LS
      htpos hL ht hprod_lt hDpos hretSel hbSel hpc hra hx10 hx11 hx12 hx13 hx14
  let D_fn : Fin t → Nat := fun i => getU s (D_ptr + 8 * L * i.val) L
  have hlog_fn_eq : (fun i => if i < t then intLog2BinSqSpec (getU s (D_ptr + 8 * L * i) L) else 0) =
      (fun i => if h : i < t then intLog2BinSqSpec (D_fn ⟨i, h⟩) else 0) := by
    funext i; by_cases h : i < t <;> simp only [h, ↓reduceIte, ↓reduceDIte, D_fn]
  rw [hlog_fn_eq] at hmax
  obtain ⟨_, hdual_le, hspread_le⟩ :=
    dualSelectSuffix_spread_transfer htpos hs₀_lt D_fn (fun i => hDpos i.val i.isLt) P hq hstep hmax
  refine ⟨s', s₀, hrun, hpc', hmem', hcs', hs₀_lt, hx10', hx11', hdual_le, hspread_le, ?_⟩
  intro R_ptr tau_ptr L_c retCap sc hR htau hdisj hLc hretCap hpc_c hra_c h10c h11c h12c h13c
  exact dualCapClamp_spec hslCap hR htau hdisj (by omega) hLc hretCap
    hpc_c hra_c h10c h11c h12c h13c

-- =====================================================================
-- Section 3: Mode C Self-Dual Trichotomy & Simultaneous Primal+Dual Transfer
-- =====================================================================

/-- **Mode C Simultaneous Primal + Dual HSVP Transfer (Full Self-Dual Regime):**
When `modeCSelectCode` reports the full self-dual regime (`k_pref = t ∧ s₀ = 0`, `x12 = 1`),
a SINGLE compressed upper-triangular integer basis `Z = (1 + F) * (s • A)` (with `F`
upper-triangular, `‖action F‖ ≤ η < 1`, `∀ i, |F i i| ≤ η_diag < 1`) simultaneously serves
BOTH primal HSVP (`(1 + η_diag) / (1 - η)`) AND dual HSVP (`(1 + η) / (1 - η_diag)`)! -/
theorem modeC_simultaneous_primal_dual_transfer {t : ℕ} (ht : 0 < t)
    (A Z F : Square t) {s η η_diag γ_p γ_d : ℝ}
    (hs : 0 < s) (hγp : 0 ≤ γ_p) (hγd : 0 ≤ γ_d) (hA : A.det ≠ 0)
    (hZ : Z = (1 + F) * (s • A)) (hFtri : F.IsUpperTriangular)
    (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (hdiag : ∀ i, |F i i| ≤ η_diag) (hηd : η_diag < 1)
    (x y : Space t)
    (hshort_p : ‖action Z x‖ ≤ γ_p * rootDet |Z.det| t)
    (hshort_d : ‖action (Z⁻¹)ᵀ y‖ ≤ γ_d * rootDet |(Z⁻¹)ᵀ.det| t) :
    Z.det ≠ 0 ∧
    ‖action A x‖ ≤ ((1 + η_diag) / (1 - η)) * γ_p * rootDet |A.det| t ∧
    ‖action (A⁻¹)ᵀ y‖ ≤ ((1 + η) / (1 - η_diag)) * γ_d * rootDet |(A⁻¹)ᵀ.det| t := by
  have htne : t ≠ 0 := by omega
  obtain ⟨hZd, hprimal⟩ := primal_transfer_of_upperTriangular_error htne A Z F hs hγp hA
    hZ hFtri hF hη hdiag hηd x hshort_p
  obtain ⟨_, hdual⟩ := dual_transfer_of_upperTriangular_error htne A Z F hs hγd hA
    hZ hFtri hF hη hdiag hηd y hshort_d
  exact ⟨hZd, hprimal, hdual⟩

/-- **Top-Level Relocatable Mode C Self-Dual Contract (`modeCSelectCode`, 142 instrs):**
Runs `modeCSelectCode` at arbitrary relocatable `base` in `≤ modeCSelectCyc t L` cycles
and `modeCSelectWorkBytes t` bytes scratch, returning `x10 = k_pref`, `x11 = s₀`, and
`x12 = 1` iff full self-dual single-basis (`k_pref = t ∧ s₀ = 0`) else `x12 = 0` (disjoint
split `k_pref ≤ s₀`), with formal proof of the exact Self-Dual Trichotomy! -/
theorem modeC_self_dual_contract {regions : MemoryRegions} {image : Image}
    {base D_ptr L t logBuf regSave ret : Nat} {s : State}
    (hslice : SliceAt image base modeCSelectCode)
    (hD : BufOk regions image D_ptr (t * L) false)
    (hlog : BufOk regions image logBuf t true)
    (hsave : BufOk regions image regSave 8 true)
    (hdisj_DL : D_ptr + 8 * (t * L) ≤ logBuf ∨ logBuf + 8 * t ≤ D_ptr)
    (hdisj_DS : D_ptr + 8 * (t * L) ≤ regSave ∨ regSave + 64 ≤ D_ptr)
    (hdisj_LS : logBuf + 8 * t ≤ regSave ∨ regSave + 64 ≤ logBuf)
    (htpos : 0 < t) (hL : L < 2 ^ 28) (ht : t < 2 ^ 20)
    (hprod_lt : t * t * (64 * L * 2 ^ 24) < 2 ^ 64)
    (hDpos : ∀ i, i < t → 0 < getU s (D_ptr + 8 * L * i) L)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hbase : 0x1000 + 4 * (base + 32) < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 logBuf)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 regSave) :
    let logs : Nat → Nat := fun i => if i < t then intLog2BinSqSpec (getU s (D_ptr + 8 * L * i) L) else 0
    ∃ (s' : State) (k_pref s₀ : Nat),
      GuardedRunsLe regions image s s' (57 + t * (676 + 7 * L)) (modeCSelectCyc t L) ∧
      s'.pc = pcAt ret ∧
      MemOnlyIn2 s s' logBuf (logBuf + 8 * t) regSave (regSave + 64) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      1 ≤ k_pref ∧ k_pref ≤ t ∧ s₀ < t ∧
      s'.getReg .x10 = BitVec.ofNat 64 k_pref ∧
      s'.getReg .x11 = BitVec.ofNat 64 s₀ ∧
      s'.getReg .x12 = BitVec.ofNat 64 (if k_pref = t ∧ s₀ = 0 then 1 else 0) ∧
      ((k_pref = t ∧ s₀ = 0) ∨ k_pref ≤ s₀) ∧
      (∀ j ∈ Finset.Icc 1 t, prefixScale (logQuantDiag (t := t) logs) k_pref ≤
        prefixScale (logQuantDiag (t := t) logs) j) ∧
      (∀ u ∈ Finset.range t, suffixScale (logQuantDiag (t := t) logs) u ≤
        suffixScale (logQuantDiag (t := t) logs) s₀) :=
  modeCSelect_spec hslice hD hlog hsave hdisj_DL hdisj_DS hdisj_LS
    htpos hL ht hprod_lt hDpos hret hbase hpc hra hx10 hx11 hx12 hx13 hx14

-- =====================================================================
-- Section 4: Concrete Code-Size, Compact `int16_t` `U`, & Config Sanity
-- =====================================================================

/-- Exact verified code-size & compact `int16_t` `U` table metrics for Project 2. -/
theorem dual_reference_metrics :
    modeACodeBundle.length = 1198 ∧
    4 * modeACodeBundle.length = 4792 ∧
    modeBCodeBundle.length = 1414 ∧
    4 * modeBCodeBundle.length = 5656 ∧
    modeCSelectCode.length = 142 ∧
    4 * modeCSelectCode.length = 568 ∧
    -- Compact `int16_t` `U` table byte footprints (2 bytes/entry, rounded to 8-byte dwords):
    8 * halfWordsFor (colUpperCount 16) = 240 ∧
    8 * halfWordsFor (colUpperCount 32) = 992 ∧
    8 * halfWordsFor (colUpperCount 64) = 4032 ∧
    8 * halfWordsFor (colUpperCount 128) = 16256 := by
  refine ⟨modeACodeBundle_length, by rw [modeACodeBundle_length],
    modeBCodeBundle_length, by rw [modeBCodeBundle_length],
    modeCSelectCode_length, by rw [modeCSelectCode_length],
    by decide, by decide, by decide, by decide⟩

/-- Non-vacuous concrete `WtuCfg.Valid` witnesses for `k = 16` (`w_inv = 2`, 128-bit frac)
and `k = 32` (`w_inv = 3`, 192-bit frac), matching `dual_params.py`. -/
theorem dual_wtuCfg_valid_examples :
    WtuCfg.Valid { k := 16, w_inv := 2 } ∧
    WtuCfg.Valid { k := 32, w_inv := 3 } := by
  constructor <;> refine ⟨by decide, by decide, by decide, by decide⟩

/-- Non-vacuous concrete `ScaleCfg.Valid` witnesses for Mode A (`modeB = 0`) and Mode B
(`modeB = 1`) at `k = 32` (`L_D = 4`, `L_Z = 2`, `w_sqrt = 2`, `L_res = 2`). -/
theorem dual_scaleCfg_valid_examples :
    ScaleCfg.Valid { k := 32, L_D := 4, L_Z := 2, w_sqrt := 2, L_res := 2, modeB := 0 } ∧
    ScaleCfg.Valid { k := 32, L_D := 4, L_Z := 2, w_sqrt := 2, L_res := 2, modeB := 1 } := by
  constructor
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, Or.inl rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, Or.inr rfl⟩

end Compressor.Dual
