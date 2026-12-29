import Challenge
import Submission.Common.MemLib
import Submission.Babai.Layout

/-!
# `dim-65` Randomized DGS Tower — Memory Layout, Constants & `DimensionLayoutValid`

Defines the frozen scratch memory map (`[0x0, 0x400000)` Step 0/1, `[0x400000, 0x500000)`
trial metadata, `[0x500000, ...)` Struct-of-Arrays Light/Heavy tower arena), proves
`DimensionLayoutValid` for ALL `2,145` pairs `1 ≤ k ≤ p ≤ 65` with `S_CLAIM = 2^67 - 2^62`,
and proves that EVERY scratch sub-buffer and tower arena slot fits cleanly inside
`dimensionRegions` with 8-byte alignment (`BufOk`).
-/

set_option autoImplicit false

namespace Submission.Tower

open HermiteSVP HermiteSVP.Riscv Submission.Common Submission.Babai

-- =====================================================================
-- Section 1: Locked Headline Claim Constants (`dim65-spec.md §1`)
-- =====================================================================

def N_MAX : Nat := 65
def GAMMA_NUM : Nat := 2951135
def GAMMA_DEN : Nat := 1000000

/-- Locked worst-case cycle bound `W_claim = ⌈2^{98.65}⌉` (OPT-5C `k_tr = 18`, 1-FIFO). -/
def W_CLAIM : Nat := 497289251314169983639427077799

/-- Locked space bound `S_claim = 2^67 - 2^62 = 2^{66.9542}` bits. -/
def S_CLAIM : Nat := 2 ^ 67 - 2 ^ 62

/-- Conservative `.rodata` cap (`16 KiB`, 16-byte aligned; actual `.rodata` `< 2 KiB`). -/
def MAX_DATA_BYTES : Nat := 16384

theorem W_CLAIM_pos : 0 < W_CLAIM := by decide
theorem W_CLAIM_le_max : W_CLAIM ≤ MAX_CYCLES := by decide
theorem GAMMA_pos : 0 < GAMMA_NUM ∧ 0 < GAMMA_DEN := by decide
theorem N_MAX_supported : SupportedDimension N_MAX := ⟨by decide, by decide⟩

-- =====================================================================
-- Section 2: Challenge Input/Output Limbs & `DimensionLayoutValid` (ALL 2,145 pairs)
-- =====================================================================

theorem entryBits_bounds {p : Nat} (hp1 : 0 < p) (hp : p ≤ 65) :
    17 ≤ riscvDimensionEntryBits p ∧ riscvDimensionEntryBits p ≤ 33 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have hlo : 1 ≤ p ⌈/⌉ 4 := by
    by_contra h
    have h0 : p ⌈/⌉ 4 ≤ 0 := by omega
    have hle : p ≤ 0 * 4 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).mp h0
    omega
  have hhi : p ⌈/⌉ 4 ≤ 17 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).mpr (by omega)
  omega

theorem inputLimbs_eq_one {p : Nat} (hp1 : 0 < p) (hp : p ≤ 65) :
    inputLimbs p = 1 := by
  have ⟨hlo, hhi⟩ := entryBits_bounds hp1 hp
  unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
  have hge1 : 1 ≤ (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 := by
    by_contra h
    have h0 : (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 ≤ 0 := by omega
    have hle : riscvDimensionEntryBits p + 1 ≤ 0 * 64 :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).mp h0
    omega
  have hle1 : (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 ≤ 1 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).mpr (by omega)
  omega

theorem outputLimbs_eq_one {p : Nat} (hp1 : 0 < p) (hp : p ≤ 65) :
    outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := by
  have ⟨hlo, hhi⟩ := entryBits_bounds hp1 hp
  unfold outputLimbs GAMMA_NUM GAMMA_DEN OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
  have hceil : (2951135 : Nat) ⌈/⌉ 1000000 = 3 := by
    have h1 : (2951135 : Nat) ⌈/⌉ 1000000 ≤ 3 :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < 1000000)).mpr (by decide)
    have h2 : ¬((2951135 : Nat) ⌈/⌉ 1000000 ≤ 2) := fun h => by
      have := (ceilDiv_le_iff_le_mul (by decide : 0 < 1000000)).mp h
      omega
    omega
  dsimp only
  rw [hceil]
  have hlog : Nat.log2 3 = 1 := by decide
  rw [hlog]
  have hge1 : 1 ≤ (riscvDimensionEntryBits p + 10 + (1 + 1) + 1) ⌈/⌉ 64 := by
    by_contra h
    have h0 : (riscvDimensionEntryBits p + 10 + (1 + 1) + 1) ⌈/⌉ 64 ≤ 0 := by omega
    have hle : riscvDimensionEntryBits p + 10 + (1 + 1) + 1 ≤ 0 * 64 :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).mp h0
    omega
  have hle1 : (riscvDimensionEntryBits p + 10 + (1 + 1) + 1) ⌈/⌉ 64 ≤ 1 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).mpr (by omega)
  omega

theorem inputBytes_le {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    inputBytes p k = 8 * (1 + k * k) ∧ inputBytes p k ≤ 33808 := by
  have h1 := inputLimbs_eq_one (by omega) hp
  unfold inputBytes
  rw [h1, Nat.mul_one]
  refine ⟨rfl, ?_⟩
  have hkk : k * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem outputBytes_le {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    outputBytes p k GAMMA_NUM GAMMA_DEN = 8 * k ∧
    outputBytes p k GAMMA_NUM GAMMA_DEN ≤ 520 := by
  have h1 := outputLimbs_eq_one (by omega) hp
  unfold outputBytes
  rw [h1, Nat.mul_one]
  exact ⟨rfl, by omega⟩

theorem fixedSpaceBits_le {p k : Nat} {image : Image}
    (himg : image.byteSize < MAX_PROGRAM_BYTES)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    fixedSpaceBits p k image GAMMA_NUM GAMMA_DEN ≤ 9000000 := by
  have hin := (inputBytes_le hk hkp hp).2
  have hout := (outputBytes_le hk hkp hp).2
  unfold fixedSpaceBits WORD_BITS
  unfold MAX_PROGRAM_BYTES at himg
  omega

theorem dataBase_ge {image : Image} (hdata : image.data.length ≤ MAX_DATA_BYTES) :
    2 ^ 64 - 16384 ≤ Riscv.dataBase image := by
  unfold Riscv.dataBase MEMORY_BYTES MAX_DATA_BYTES at *
  omega

/-- **Complete `DimensionLayoutValid` Proof for ALL `2,145` pairs `1 ≤ k ≤ p ≤ 65`:**
Works for ANY image with `image.byteSize < 2^20` and `image.data.length ≤ 16384`. -/
theorem dimensionLayoutValid_all {image : Image}
    (himg : image.byteSize < MAX_PROGRAM_BYTES)
    (hdata : image.data.length ≤ MAX_DATA_BYTES)
    {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    DimensionLayoutValid p k image S_CLAIM GAMMA_NUM GAMMA_DEN := by
  have hfsb := fixedSpaceBits_le himg hk hkp hp
  have hin := (inputBytes_le hk hkp hp).2
  have hout := (outputBytes_le hk hkp hp).2
  have hdb := dataBase_ge hdata
  unfold DimensionLayoutValid dimensionRegions riscvDimensionOutputBase
    DIMENSION_INPUT_BASE S_CLAIM
  dsimp only
  refine ⟨himg, by omega, ?_⟩
  omega

theorem scratch_base_aligned {image : Image} {p k : Nat}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 % 8 = 0 ∧
    (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 ≤ 0x208618 := by
  have ⟨hinEq, hinLe⟩ := inputBytes_le hk hkp hp
  have ⟨houtEq, houtLe⟩ := outputBytes_le hk hkp hp
  unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE
  dsimp only
  rw [hinEq, houtEq]
  exact ⟨by omega, by omega⟩

/-- Lower bound on available scratch bytes across ALL `1 ≤ k ≤ p ≤ 65`. -/
theorem scratch_size_ge {image : Image}
    (himg : image.byteSize < MAX_PROGRAM_BYTES)
    {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    2 ^ 64 - 2 ^ 59 - 2 ^ 21 ≤
      (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.2 := by
  have hfsb := fixedSpaceBits_le himg hk hkp hp
  unfold dimensionRegions S_CLAIM
  dsimp only
  omega

-- =====================================================================
-- Section 3: Generic `BufOk` Constructors for Scratch, Output, Input & Data
-- =====================================================================

/-- Any 8-byte-aligned sub-range `[off, off + 8 * L) ⊆ [0, scratch.2)` is a valid
readable and writable `BufOk` buffer whenever `DimensionLayoutValid` holds. -/
theorem bufOk_of_scratch {image : Image} {p k off L : Nat} {w : Bool}
    (hval : DimensionLayoutValid p k image S_CLAIM GAMMA_NUM GAMMA_DEN)
    (halign : (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 % 8 = 0)
    (hoff : off % 8 = 0)
    (hfit : off + 8 * L ≤ (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.2) :
    BufOk (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
      ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + off) L w := by
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  have hdb_le : Riscv.dataBase image ≤ MEMORY_BYTES := by
    unfold Riscv.dataBase MEMORY_BYTES; omega
  have hend : regs.scratch.1 + regs.scratch.2 ≤ MEMORY_BYTES := hval.2.2.trans hdb_le
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  unfold MemoryRegions.permits regionContains
  have h1 : regs.scratch.1 ≤ regs.scratch.1 + off + 8 * i := by omega
  have h2 : regs.scratch.1 + off + 8 * i + 8 ≤ regs.scratch.1 + regs.scratch.2 := by omega
  have hdec : decide (regs.scratch.1 ≤ regs.scratch.1 + off + 8 * i ∧
      regs.scratch.1 + off + 8 * i + 8 ≤ regs.scratch.1 + regs.scratch.2) = true :=
    decide_eq_true ⟨h1, h2⟩
  rw [hdec]
  simp only [Bool.or_true, Bool.true_or]

/-- The challenge output buffer `[regions.output.1, regions.output.1 + 8 * k)` is `BufOk`. -/
theorem bufOk_output {image : Image} {p k : Nat} {w : Bool}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    BufOk (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
      (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 k w := by
  have ⟨hinEq, hinLe⟩ := inputBytes_le hk hkp hp
  have ⟨houtEq, houtLe⟩ := outputBytes_le hk hkp hp
  unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE
  dsimp only
  rw [hinEq, houtEq]
  refine ⟨by omega, by unfold MEMORY_BYTES; omega, fun i hi => ?_⟩
  unfold MemoryRegions.permits regionContains
  have h1 : 0x200000 + 8 * (1 + k * k) ≤ 0x200000 + 8 * (1 + k * k) + 8 * i := by omega
  have h2 : 0x200000 + 8 * (1 + k * k) + 8 * i + 8 ≤
      0x200000 + 8 * (1 + k * k) + 8 * k := by omega
  have hdec : decide (0x200000 + 8 * (1 + k * k) ≤ 0x200000 + 8 * (1 + k * k) + 8 * i ∧
      0x200000 + 8 * (1 + k * k) + 8 * i + 8 ≤
      0x200000 + 8 * (1 + k * k) + 8 * k) = true := decide_eq_true ⟨h1, h2⟩
  rw [hdec]
  simp only [Bool.or_true, Bool.true_or]

/-- Any 8-byte-aligned slice of `.rodata` `[off, off + 8 * L) ⊆ [0, image.data.length)`
is read-only `BufOk` (`w = false`). -/
theorem bufOk_rodata {image : Image} {p k off L : Nat}
    (hdata : image.data.length ≤ MEMORY_BYTES)
    (hoff : off % 8 = 0)
    (hfit : off + 8 * L ≤ image.data.length) :
    BufOk (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
      (Riscv.dataBase image + off) L false := by
  have hdb_mod : Riscv.dataBase image % 8 = 0 := by
    unfold Riscv.dataBase; omega
  have hdb_end : Riscv.dataBase image + image.data.length ≤ MEMORY_BYTES := by
    unfold Riscv.dataBase
    unfold MEMORY_BYTES at hdata ⊢
    omega
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  unfold MemoryRegions.permits regionContains
  have h1 : Riscv.dataBase image ≤ Riscv.dataBase image + off + 8 * i := by omega
  have h2 : Riscv.dataBase image + off + 8 * i + 8 ≤
      Riscv.dataBase image + image.data.length := by omega
  have hdec : decide (Riscv.dataBase image ≤ Riscv.dataBase image + off + 8 * i ∧
      Riscv.dataBase image + off + 8 * i + 8 ≤
      Riscv.dataBase image + image.data.length) = true := decide_eq_true ⟨h1, h2⟩
  rw [hdec]
  simp only [Bool.not_false, Bool.true_and, Bool.or_true]

-- =====================================================================
-- Section 4: Frozen Scratch Memory Map (`Region A / B / C`)
-- =====================================================================

/-- Region A `[0x000000, 0x400000)` (`4 MiB`): Step 0 & Step 1 workspace + 4-limb `p · B_0^{LLL}`. -/
def REGION_A_OFF : Nat := 0x000000
def REGION_A_BYTES : Nat := 0x400000
/-- Locked `#118` Region A sub-offsets: `p · B_0^{LLL}` (`m × k`, row-major `j * k + i`, 4 signed limbs)
and Step 0 reduced `B'` (`m × k`, same layout). -/
def OFF_PB0 : Nat := 0x001000
def OFF_B_ORIG : Nat := 0x030000

/-- Region B `[0x400000, 0x500000)` (`1 MiB`): Trial metadata, Babai states, Klein tables, scratch. -/
def REGION_B_OFF : Nat := 0x400000
def REGION_B_BYTES : Nat := 0x100000

/-- Region C `[0x500000, ...)`: Struct-of-Arrays (SoA) Light/Heavy Tower Arena. -/
def REGION_C_OFF : Nat := 0x500000

-- Region B sub-buffer offsets (all 8-byte aligned, strictly disjoint inside [0x400000, 0x500000)):

/-- Per-level `BabaiState` stride (`17,408` B = `2,176` words ≥ `stateBytes 65 = 17,192` B). -/
def BABAI_STATE_STRIDE : Nat := 0x4400
/-- 14 `BabaiState` slots (`m = 0..13`, 1-indexed `1..13`), `[0x400000, 0x43B800)`. -/
def OFF_BABAI_STATES : Nat := 0x400000
def babaiStateOff (m : Nat) : Nat := OFF_BABAI_STATES + m * BABAI_STATE_STRIDE

/-- `P = 126` 2-limb signed `M_{Klein}[i, j]`, `[0x440000, 0x451000)` (`68 KiB`). -/
def OFF_M_KLEIN : Nat := 0x440000
def SIZE_M_KLEIN : Nat := 0x11000

/-- `P = 63` `int64` `MU_BABAI[j * d + k]` (`d ≤ 65`), `[0x452000, 0x45B000)` (`36 KiB`). -/
def OFF_MU_BABAI : Nat := 0x452000
def SIZE_MU_BABAI : Nat := 0x9000

/-- `D_BABAI[0..d-1]` (`d` `uint64` words), `[0x45B000, 0x45B400)` (`1 KiB`). -/
def OFF_D_BABAI : Nat := 0x45B000
def SIZE_D_BABAI : Nat := 0x400

/-- Klein 1D tables (`inv_sig2_fp`, `C_max_fp`, `m_j`) at `0x45C000`, save area at `0x45D000` (`#118`). -/
def OFF_KLEIN_META : Nat := 0x45C000
def OFF_KLEIN_SAVE : Nat := 0x45D000
def SIZE_KLEIN_META : Nat := 0x4000

/-- `S12` `GF(2^k)^×` column tables `T^{(c)}[0..64]` (`3` cycles × `0x800` B) + level descriptors,
`[0x460000, 0x464000)` (`16 KiB`). -/
def OFF_FLAGS : Nat := 0x460000
def FLAG_CYCLE_STRIDE : Nat := 0x800
def flagTableOff (cyc : Nat) : Nat := OFF_FLAGS + cyc * FLAG_CYCLE_STRIDE
def OFF_LEVEL_DESC : Nat := 0x462000
def SIZE_FLAGS : Nat := 0x4000

/-- Step 1 / Step 3 / Trial metadata `[0x464000, 0x468000)` (`16 KiB`, synced with `#118`):
- `p_limbs` (4 words = 32 B) at `0x464000`
- `psi_arr` (`65 × 4` words = `2,080` B) at `0x464020`
- `T_sq` (`2` words `uint128` = `16` B) at `0x464840`
- `qcnt256` (`4` words = `32` B) at `0x464850`
- `d_babai_scale_shift` (`1w`) at `0x464870`, `m_active` (`1w`) at `0x464878`,
  `s_p_shift` (`1w`) at `0x464880`, `s_top_sq` (`2w`) at `0x464888`
- tower scalar state (`epoch`, `ambient_k`, `outPtr`, etc.) at `0x4648A0`
- tower call stack (`4 KiB`) at `0x467000` -/
def OFF_STEP1_META : Nat := 0x464000
def OFF_P_LIMBS : Nat := 0x464000
def OFF_PSI_ARR : Nat := 0x464020
def OFF_T_SQ : Nat := 0x464840
def OFF_QCNT256 : Nat := 0x464850
def OFF_D_BABAI_SHIFT : Nat := 0x464870
def OFF_M_ACTIVE : Nat := 0x464878
def OFF_S_P_SHIFT : Nat := 0x464880
def OFF_S_TOP_SQ : Nat := 0x464888
def OFF_TRIAL_SCALARS : Nat := 0x4648A0
def OFF_TOWER_STACK : Nat := 0x467000

/-- Working vector buffers `[0x468000, 0x478000)` (`64 KiB`):
- `w_cur[0..13]` (`14` levels × `0x280` = `640` B ≥ `65 * 8 = 520` B) at `0x468000`
- `w_tmp1`, `w_tmp2`, `w_shift`, `w_dec` (`4 × 0x280`) at `0x46A300`
- `packed_tmp` (`16` words = `128` B) at `0x46AD00`
- Step 3 reconstruction scratch (`v_out` `65` words + multi-limb acc/div/nsq) at `0x46B000` -/
def OFF_VEC_SCRATCH : Nat := 0x468000
def VEC_STRIDE : Nat := 0x280
def wCurOff (m : Nat) : Nat := OFF_VEC_SCRATCH + m * VEC_STRIDE
def OFF_W_TMP1 : Nat := 0x46A300
def OFF_W_TMP2 : Nat := 0x46A580
def OFF_W_SHIFT : Nat := 0x46A800
def OFF_W_DEC : Nat := 0x46AA80
def OFF_PACKED_TMP : Nat := 0x46AD00
def OFF_STEP3_SCRATCH : Nat := 0x46B000
def OFF_VEC_SCRATCH_END : Nat := 0x478000

theorem babaiState_fits_stride {d : Nat} (hd : d ≤ 65) :
    stateBytes d ≤ BABAI_STATE_STRIDE := by
  unfold stateBytes stateWords triWords BABAI_STATE_STRIDE
  have h : d * (d - 1) ≤ 65 * 64 := Nat.mul_le_mul hd (by omega)
  omega

theorem regionB_layout_valid :
    OFF_BABAI_STATES + 14 * BABAI_STATE_STRIDE ≤ OFF_M_KLEIN ∧
    OFF_M_KLEIN + SIZE_M_KLEIN ≤ OFF_MU_BABAI ∧
    OFF_MU_BABAI + SIZE_MU_BABAI ≤ OFF_D_BABAI ∧
    OFF_D_BABAI + SIZE_D_BABAI ≤ OFF_KLEIN_META ∧
    OFF_KLEIN_META + SIZE_KLEIN_META ≤ OFF_FLAGS ∧
    OFF_FLAGS + 3 * FLAG_CYCLE_STRIDE ≤ OFF_LEVEL_DESC ∧
    OFF_FLAGS + SIZE_FLAGS ≤ OFF_STEP1_META ∧
    OFF_P_LIMBS + 32 ≤ OFF_PSI_ARR ∧
    OFF_PSI_ARR + 65 * 32 ≤ OFF_T_SQ ∧
    OFF_T_SQ + 16 ≤ OFF_QCNT256 ∧
    OFF_QCNT256 + 32 ≤ OFF_TRIAL_SCALARS ∧
    OFF_TRIAL_SCALARS + 128 ≤ OFF_TOWER_STACK ∧
    OFF_TOWER_STACK + 0x1000 ≤ OFF_VEC_SCRATCH ∧
    OFF_VEC_SCRATCH + 14 * VEC_STRIDE ≤ OFF_W_TMP1 ∧
    OFF_W_TMP1 + VEC_STRIDE ≤ OFF_W_TMP2 ∧
    OFF_W_TMP2 + VEC_STRIDE ≤ OFF_W_SHIFT ∧
    OFF_W_SHIFT + VEC_STRIDE ≤ OFF_W_DEC ∧
    OFF_W_DEC + VEC_STRIDE ≤ OFF_PACKED_TMP ∧
    OFF_PACKED_TMP + 128 ≤ OFF_STEP3_SCRATCH ∧
    OFF_STEP3_SCRATCH + 0xD000 ≤ OFF_VEC_SCRATCH_END ∧
    OFF_VEC_SCRATCH_END ≤ REGION_C_OFF := by
  decide

-- =====================================================================
-- Section 5: Struct-of-Arrays (SoA) Tower Arena Parameters & Space Proof
-- =====================================================================

/-- Light (`L_f = 11`, `[5, 6]`) coset bit-lengths `a_1 .. a_11` matching `1fifo-opt5c-26dim.json` (`#283`). -/
def lightAList (k : Nat) : List Nat :=
  let c1 : List Nat :=
    if k == 65 then [9, 16, 14, 13, 13]
    else if k == 64 then [8, 15, 14, 14, 13]
    else if k == 63 then [7, 13, 15, 14, 14]
    else if k == 62 then [6, 14, 15, 14, 13]
    else
      let c10 := max (k - 53) 5
      let c11 := max (k - 48) 6
      let c12 := max (k - 48) 6
      let rem := k - (c10 + c11 + c12)
      [c10, c11, c12, rem / 2, rem - rem / 2]
  let c2 : List Nat :=
    if k == 65 then [11, 11, 11, 11, 11, 10]
    else if k == 64 then [11, 11, 11, 11, 10, 10]
    else
      let q := k / 6
      let r := k % 6
      List.ofFn (fun i : Fin 6 => q + if i.val < r then 1 else 0)
  (c1 ++ c2).map (fun c => k - c)

/-- Heavy (`L_f = 13`, `[4, 4, 5]`) coset bit-lengths `a_1 .. a_13` matching `1fifo-opt5c-26dim.json` (`#283`). -/
def heavyAList (k : Nat) : List Nat :=
  let c1 : List Nat :=
    if k == 65 then [11, 19, 16, 19]
    else
      let c10 := max (k - 53) 6
      let c11 := max (k - 48) 7
      let c12 := max (k - 48) 7
      [c10, c11, c12, k - (c10 + c11 + c12)]
  let c2 : List Nat :=
    if k == 65 then [16, 16, 16, 17]
    else
      let q := k / 4
      let r := k % 4
      List.ofFn (fun i : Fin 4 => q + if i.val < r then 1 else 0)
  let c3 : List Nat :=
    if k == 65 then [13, 13, 13, 13, 13]
    else
      let q := k / 5
      let r := k % 5
      List.ofFn (fun i : Fin 5 => q + if i.val < r then 1 else 0)
  (c1 ++ c2 ++ c3).map (fun c => k - c)

/-- Uniform slot word counts: `8` words (`512` b = `64` B) for Light, `10` words (`640` b = `80` B) for Heavy. -/
def LIGHT_SLOT_WORDS : Nat := 8
def HEAVY_SLOT_WORDS : Nat := 10
def LIGHT_FIFO_CAP : Nat := 109
def HEAVY_FIFO_CAP : Nat := 127

/-- Exact shift `shift_m = log2(level_div_exact(m))` (`M_5 = 2M_0` Light; `M_4 = 2M_0, M_8 = 4M_0` Heavy). -/
def lightLevelShift (m : Nat) : Nat :=
  if m < 5 then 0 else if m < 11 then 1 else 2

def heavyLevelShift (m : Nat) : Nat :=
  if m < 4 then 0 else if m < 8 then 1 else if m < 13 then 2 else 3

/-- Metadata bytes for a single level (`m` is 1-indexed): `4` B/coset for FIFO (`m = 2`),
`2` B/coset for 1-slot (`m = 1, 3..L_f`). Always divisible by `8` whenever `a ≥ 2`. -/
def levelMetaBytes (m a : Nat) : Nat :=
  (if m == 2 then 4 else 2) * 2 ^ a

/-- Data bytes for a single level (`m` is 1-indexed): `C * 8 * slotWords` B/coset for FIFO (`m = 2`),
`8 * slotWords` B/coset for 1-slot (`m = 1, 3..L_f`). Every slot is 8-byte aligned! -/
def levelDataBytes (m a fifoCap slotWords : Nat) : Nat :=
  (if m == 2 then fifoCap else 1) * (8 * slotWords) * 2 ^ a

/-- Sum of metadata bytes across levels `1..L_f` for a given `aList`. -/
def totalMetaBytes (aList : List Nat) : Nat :=
  (List.zipIdx aList 1).foldl (fun acc ⟨a, m⟩ => acc + levelMetaBytes m a) 0

/-- Sum of data bytes across levels `1..L_f` for a given `(aList, fifoCap, slotWords)`. -/
def totalDataBytes (aList : List Nat) (fifoCap slotWords : Nat) : Nat :=
  (List.zipIdx aList 1).foldl (fun acc ⟨a, m⟩ => acc + levelDataBytes m a fifoCap slotWords) 0

/-- Total Region C SoA arena bytes:
`Light_meta` + `Heavy_meta` (disjoint, zero cross-contamination!) + `max(Light_data, Heavy_data)`. -/
def arenaTotalBytes (k : Nat) : Nat :=
  totalMetaBytes (lightAList k) +
  totalMetaBytes (heavyAList k) +
  max (totalDataBytes (lightAList k) LIGHT_FIFO_CAP LIGHT_SLOT_WORDS)
      (totalDataBytes (heavyAList k) HEAVY_FIFO_CAP HEAVY_SLOT_WORDS)

/-- Guaranteed minimum scratch size across ALL `1 ≤ k ≤ p ≤ 65` (`2^64 - 2^59 - 2^21` bytes). -/
def MIN_SCRATCH_BYTES : Nat := 2 ^ 64 - 2 ^ 59 - 2 ^ 21

/-- **Complete SoA Tower Arena Capacity Certificate for ALL `40 ≤ k ≤ 65`:**
Every `Light_meta`, `Heavy_meta`, and `Shared_data` buffer fits strictly inside
`[REGION_C_OFF, MIN_SCRATCH_BYTES)` with > 320 PiB headroom at `k = 65`! -/
theorem arena_fits_all_k :
    ∀ k : Fin 26,
      REGION_C_OFF + arenaTotalBytes (40 + k.val) ≤ MIN_SCRATCH_BYTES ∧
      (lightAList (40 + k.val)).length = 11 ∧
      (heavyAList (40 + k.val)).length = 13 ∧
      (lightAList (40 + k.val)).all (fun a => 2 ≤ a && a ≤ 56) = true ∧
      (heavyAList (40 + k.val)).all (fun a => 2 ≤ a && a ≤ 56) = true := by
  decide

theorem arena_fits_scratch {image : Image}
    (himg : image.byteSize < MAX_PROGRAM_BYTES)
    {p k m : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    (hmLo : 40 ≤ m) (hmHi : m ≤ 65) :
    REGION_C_OFF + arenaTotalBytes m ≤
      (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.2 := by
  have h1 := (arena_fits_all_k ⟨m - 40, by omega⟩).1
  have hmEq : 40 + (m - 40) = m := by omega
  rw [hmEq] at h1
  exact h1.trans (scratch_size_ge himg hk hkp hp)

theorem levelMetaBytes_aligned {m a : Nat} (ha : 2 ≤ a) :
    levelMetaBytes m a % 8 = 0 := by
  unfold levelMetaBytes
  have h4 : 4 ∣ 2 ^ a := by
    have hpow : 2 ^ a = 2 ^ 2 * 2 ^ (a - 2) := by
      rw [← Nat.pow_add, show 2 + (a - 2) = a by omega]
    rw [hpow]; exact ⟨2 ^ (a - 2), rfl⟩
  obtain ⟨t, ht⟩ := h4
  rw [ht]
  split_ifs <;> omega

theorem levelDataBytes_aligned (m a fifoCap slotWords : Nat) :
    levelDataBytes m a fifoCap slotWords % 8 = 0 := by
  unfold levelDataBytes
  have hmul : ∀ c : Nat, c * (8 * slotWords) * 2 ^ a = 8 * (c * slotWords * 2 ^ a) :=
    fun c => by ring
  rw [hmul]
  exact Nat.mul_mod_right 8 _

end Submission.Tower
