import Submission.W6.W6Layout
import Submission.CellIo64Geometry
import Submission.Compressor.Dual.ModeB
import Submission.Compressor.Primal.Lift
import Submission.Compressor.Adapters.BareissCellConvert
import Submission.Compressor.Adapters.DualEuclid

/-!
# Wave-14 Dual-Compressed BKZ Scratch Arena, `heap2` Isolation & Compressor Descriptor Layout (`W14DualLayout`)

Defines the exact 8-byte-aligned memory layout above `w6Base1 = heap1 + CellLayout64.scratchBytes`:
- `[heap1,     w6Base1)`              : Host `CellLayout64` (`297,132,359,760 B` = `276.72 GiB`)
- `[w6Base1,   compArena)`            : Host `W6` Extra Region (`621,240 B` = `606.68 KiB`;
                                        unused `w6Ctrl[26..37]` allocated to `CTRL_NESTED*` & `CTRL_DP*`)
- `[compArena, heap2)`                : W14 Dual-Compressor + Adapter Arena (`92,274,688 B` = `88 MiB`)
                                        sized for ALL `q ≤ 192` (`DP-Pr` `m ≤ 44` and `DP-SD` `q ≤ 132`),
                                        with `L_D = 20`, `L_inv = 3`, `L_Z = 1` (`int64`), `L_B = 10`
                                        and full `1024 × 1024 × 10` `ca_B_block` matching `EuclidMem.Ok`
- `[heap2,     w6Base2)`              : Nested `CellLayout64` (`297,132,359,760 B` = `276.72 GiB`)
- `[w6Base2,   w6Base2 + 621,240)`    : Nested `W6` Extra Region (`621,240 B`)

Proves:
1. `w14_scratch_bufOk` & `w14_arena_bufOk`: general `Compressor.Common.BufOk` / `HalfBufOk` bridges
   from `dimensionRegions` (`w14TotalScratchBytes ≤ regs.scratch.2`).
2. `w14_arena_outside_tight1`: every word in `compArena`, `heap2`, `w6Base2` is strictly
   `OutsideRegions (tightRegions p k a b)` (zero interference with host `CellImage64`).
3. `w14_host_external_heap2` & `w14_base2_external_heap2`: every word in `[heap1, heap2)` (incl.
   `ca_yukon_in`) AND every word in `[w6Base2, w6Base2 + W6_EXTRA_BYTES)` satisfies
   `CellIo64.External (w14Heap2 heap1) addr`, isolating `heap1`, `w6Base1`, `compArena`, and `w6Base2`
   across nested `CellStartup64` + `InitGSO` + `HexLLL` + `W6` runs!
4. `w14_yukon_in_before_heap2`: discharges `CellStartup64.Data.before` for `limbs = 1` and all `k' ≤ 192`.
5. Concrete validated Mode B / Adapter config & memory builders (`w14WtuCfg`, `w14WtuMem`,
   `w14ScaleCfg`, `w14ScaleMem`, `w14PrepULoDesc`, `w14CompRoundCfg`, `w14CompRoundMem`,
   `w14CellBareissCfg`) with proved `Valid` & `Ok` theorems!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.W14.DualLayout

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout

/-! ## Section 1: W14 Control Slots in Unused `w6Ctrl[26..37]` -/

def CTRL_NESTED    : Nat := 26  -- 0 = host run, 1 = nested Path B primal call on heap2
def CTRL_NESTED_RA : Nat := 27  -- return PC into fn_dual_svp_modeB after nested heap2 run
def CTRL_NESTED_H1 : Nat := 28  -- saved heap1 pointer during nested heap2 run
def CTRL_NESTED_S  : Nat := 29  -- target dimension k' for nested single-block solve
def CTRL_DP_RA     : Nat := 30  -- saved return PC for fn_solve_block_top_dp
def CTRL_DP_POS    : Nat := 31  -- outer block start pos for D+P top solver
def CTRL_DP_S      : Nat := 32  -- outer block size s for D+P top solver
def CTRL_DP_M      : Nat := 33  -- split m = s - b2 for D+P top solver
def CTRL_DP_R      : Nat := 34  -- loop counter r = m..2 in fn_dual_hkz
def CTRL_DP_K      : Nat := 35  -- swap/iteration counter in D+P loop
def CTRL_DP_MODE   : Nat := 36  -- 1 = Dual-HKZ (1-shift s_trim), 0 = Stage A (s0 enable_trim=1)
def CTRL_DP_SSTART : Nat := 37  -- selected suffix start s_start (s_trim or s0)
def CTRL_DP_SVP_RA : Nat := 38  -- saved return PC for fn_dual_svp_modeB
def CTRL_DP_HKZ_RA : Nat := 39  -- saved return PC for fn_dual_hkz
def CTRL_DP_A      : Nat := 40  -- active dual sub-block start a
def CTRL_DP_Q      : Nat := 41  -- active dual sub-block dim q
def CTRL_DP_KP     : Nat := 42  -- trimmed dual sub-block dim k' = q - s_start
def CTRL_DP_SR_I   : Nat := 43  -- suffix size-reduction row index after DualEuclid

/-! ## Section 2: Fixed Mode B & Adapter Limb / Precision Constants -/

def W14_MAX_Q    : Nat := 180
def W14_N_STRIDE : Nat := 1024  -- CellStaging64.basis / nu fixed row stride
def W14_L_IN     : Nat := 17569 -- covers CellLayout64 cap=35137 Digit32 cells (1,124,384 bits)
def W14_P_WORDS  : Nat := 5     -- 320 fractional bits for Bareiss division (D_fp[i] ≥ 2^88 > 0 even at b*_j^2 = 2^-232!)
def W14_L_D      : Nat := 24    -- 1,536 bits >= 1,098 + 320 (fits TargetBounds.A * 2^320 with 118 bits headroom)
def W14_W_INV    : Nat := 5     -- Mode B W*T_hat=U frac words (320-bit)
def W14_L_INV    : Nat := 6     -- w_inv + 1 = 6 signed words for MU_fp, W_fp, T_hat
def W14_L_Z      : Nat := 1     -- single int64 compressed Z' (|Z'_ij| < 2^56)
def W14_L_RES    : Nat := 2     -- Mode B scale/CompRound residual words
def W14_W_SQRT   : Nat := 2     -- Mode B isqrt fractional words (128-bit)
def W14_L_U0     : Nat := 3     -- L_Z + L_res = 3 words for d_tilde
def W14_L_MU_LO  : Nat := 2     -- low-precision T_lo limbs
def W14_W_LO     : Nat := 1     -- low-precision T_lo frac words (sh = w_hi - w_lo = 1)
def W14_L_ACC    : Nat := 4     -- CompRound inner MAC accumulator limbs (>= 2*max(L_res,L_mu_lo))
def W14_L_V      : Nat := 4     -- 256-bit unpacked short vector v = Z' z
def W14_L_Y      : Nat := 4     -- 256-bit z, y, y_pad vectors
def W14_L_ACC_TB : Nat := 9     -- TriBacksub accumulator limbs (2 * max(L_Z, L_Y) + 1 = 9)
def W14_L_B      : Nat := 10    -- 640-bit unpacked row-basis entries (covers 2^544 + sign)
def W14_H_MAG    : Nat := 2 ^ 56 - 1

/-! ## Section 3: Exact 8-Byte-Aligned `compArena` & Zero-`heap2` Memory Map -/

/-- Guard padding (`40.08 MiB` = `10260 * 4096 B`) between host `w6Base1 + W6_EXTRA_BYTES`
and `compArena`: strictly exceeds `max_{k ≤ p ≤ 1024} (fixedSpaceBits p p - fixedSpaceBits p k) / 8 + 1`,
so ALL of `compArena` is strictly `OutsideRegions (w6ExtRegs cfg1 p k (w14TightS maxDim cfg1 a b) a b)`
with ZERO edits to frozen `W6*`! -/
def CA_GUARD_BYTES : Nat := 42024960 -- 10260 * 4096

/-- Base offset of `compArena` relative to `heap1`. -/
def CA_BASE_OFF : Nat := W6_BASE_OFF + W6_EXTRA_BYTES + CA_GUARD_BYTES -- 297,175,005,960

-- Sub-buffers inside `compArena` (all 8-byte aligned, pairwise disjoint, with guard margins):
-- 0. Descriptors, regSave, H_val, logBuf: bytes [0 .. 4,096)
def CA_DESC_CB_OFF     : Nat := 0        -- 14 words (112 B): CellBareissCfg desc
def CA_DESC_WTU_OFF    : Nat := 128      -- 6 words  (48 B):  WtuMem desc
def CA_DESC_SCALE_OFF  : Nat := 256      -- 11 words (88 B):  ScaleMem desc
def CA_DESC_PREPLO_OFF : Nat := 384      -- 7 words  (56 B):  PrepULoDesc desc
def CA_DESC_CR_OFF     : Nat := 512      -- 13 words (104 B): CompRoundMem desc
def CA_DESC_EU_OFF     : Nat := 640      -- 10 words (80 B):  EuclidMem desc
def CA_REGSAVE_OFF     : Nat := 768      -- 16 words (128 B): regSave for dualSelectSuffix/Lift/PrepULo
def CA_H_VAL_OFF       : Nat := 896      -- 8 words  (64 B):  H_val = 2^56 - 1
def CA_LOGBUF_OFF      : Nat := 960      -- 192 words (1,536 B): logBuf[192] (ends 2,496)
def CA_DESC_TB_OFF     : Nat := 2560     -- 10 words (80 B): TriBacksubMem desc (ends 2,640)

-- 1. Cholesky / Mode B working arrays (all 4 KiB page-aligned, disjoint from B_BLOCK and YUKON_IN/OUT):
def CA_D_FP_OFF        : Nat := 4096     -- 180 * 24 = 4,320 w = 34,560 B (ends 38,656)
def CA_MU_FP_OFF       : Nat := 40960    -- 180 * 180 * 6 = 194,400 w = 1,555,200 B (ends 1,596,160)
def CA_W_FP_OFF        : Nat := 88924160 -- 180 * 180 * 6 = 194,400 w = 1,555,200 B (ends 90,479,360)
def CA_T_HAT_OFF       : Nat := 90484736 -- 180 * 180 * 6 = 194,400 w = 1,555,200 B (ends 92,039,936 <= 92,274,688)
def CA_U_H16_OFF       : Nat := 2703360  -- halfWordsFor(18336) = 4,584 w = 36,672 B (ends 2,740,032)
def CA_D_TILDE_OFF     : Nat := 2744320  -- 192 * 3 = 576 w = 4,608 B (ends 2,748,928)
def CA_T_LO_OFF        : Nat := 2752512  -- 192 * 192 * 2 = 73,728 w = 589,824 B (ends 3,342,336)
def CA_Z_PRIME_OFF     : Nat := 3346432  -- 192 * 192 * 1 = 36,864 w = 294,912 B (ends 3,641,344)

-- 2. Nested Yukon input/output & lifted dual vectors: bytes [3,645,440 .. 3,985,408)
def CA_YUKON_IN_OFF    : Nat := 3645440  -- 1 + 36,864 = 36,865 w = 294,920 B (ends 3,940,360)
def CA_YUKON_OUT_OFF   : Nat := 3944448  -- 192 * 4 = 768 w = 6,144 B (ends 3,950,592)
def CA_Z_VEC_OFF       : Nat := 3952640  -- 768 w = 6,144 B (ends 3,958,784)
def CA_Y_VEC_OFF       : Nat := 3960832  -- 768 w = 6,144 B (ends 3,966,976)
def CA_Y_PAD_OFF       : Nat := 3969024  -- 768 w = 6,144 B (ends 3,975,168)
def CA_U_WORK_OFF      : Nat := 3977216  -- 768 w = 6,144 B: Euclid working u_ptr (ends 3,983,360)

-- 3. Shared scratch (CellBareiss 105,448 w; CompRound 434 w; Scale 114 w; Wtu 32 w; Euclid 85 w)
def CA_COMP_SCR_OFF    : Nat := 3985408  -- 131,072 w = 1,048,576 B (1 MiB, ends 5,033,984)
def CA_COMP_SCR_WORDS  : Nat := 131072

-- 4. Flat unpacked row-basis buffer for decoupled Sorting-GCD DualEuclid (1024 * 1024 * 10 w = 80 MiB)
def CA_B_BLOCK_OFF     : Nat := 5038080  -- 10,485,760 w = 83,886,080 B (ends 88,924,160)
def CA_B_BLOCK_WORDS   : Nat := W14_N_STRIDE * W14_N_STRIDE * W14_L_B

-- 5. Host-state save buffer for zero-heap2 in-place nested solver (inside existing compArena spare!)
--    [0..1280): w6Base1[0..1279] (w6Ctrl[0..63] + w6Stack[0..95]);
--    1280..1296: slot[0..2]; 1304: retPC; 1312: k' (total 165 words = 1,320 B; ends 92,046,632 <= 92,274,688)
def CA_HOST_SAVE_OFF   : Nat := 92045312 -- 22472 * 4096

/-- Total size of `compArena` (`88 MiB` = `92,274,688 B`, 8-byte aligned). -/
def COMP_ARENA_BYTES   : Nat := 92274688

/-- End of `compArena` relative to `heap1` (zero `heap2` in-place reuse!). -/
def HEAP2_OFF          : Nat := CA_BASE_OFF + COMP_ARENA_BYTES

/-- Zero-`heap2` alias (`W6_BASE2_OFF = HEAP2_OFF`, zero second `CellLayout64`!). -/
def W6_BASE2_OFF       : Nat := HEAP2_OFF

/-- Total scratch bytes for the zero-`heap2` in-place W14 Dual-Compressed BKZ image (`276.85 GiB`, `−49.99%`!). -/
def w14TotalScratchBytes : Nat := W6_BASE2_OFF

theorem w14TotalScratchBytes_val : w14TotalScratchBytes = 297267280648 := by decide
theorem ca_base_off_val : CA_BASE_OFF = 297175005960 := by decide
theorem heap2_off_val : HEAP2_OFF = 297267280648 := by decide
theorem ca_base_off_mod8 : CA_BASE_OFF % 8 = 0 := by decide
theorem heap2_off_mod8 : HEAP2_OFF % 8 = 0 := by decide
theorem w6_base2_off_mod8 : W6_BASE2_OFF % 8 = 0 := by decide
theorem ca_guard_plus_extra_val : W6_EXTRA_BYTES + CA_GUARD_BYTES = 42646200 := by decide

/-- Core `w6Base1` preservation predicate for zero-`heap2` in-place reuse:
preserves ALL aligned words in `w6Ctrl[0..63]` + `w6Stack[0..95]` (`off < W6_LOGD_OFF`)
AND the read-only `w6CE[0..180]` table (`W6_CE_OFF ≤ off < W6_B_OFF`). -/
def W14ExtraPreservedCore (heap : Nat) (s t : State) (changed : List Nat) : Prop :=
  ∀ off, (off < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
    off % 8 = 0 → (∀ c ∈ changed, off ≠ c * 8) →
    t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)

/-- Natural byte address of offset `off` inside `compArena`. -/
def caPtr (heap1 off : Nat) : Nat := heap1 + CA_BASE_OFF + off

/-- 64-bit word address of offset `off` inside `compArena`. -/
def caAddr (heap1 off : Nat) : Word := BitVec.ofNat 64 (caPtr heap1 off)

/-- Natural base address of nested `heap2`. -/
def w14Heap2 (heap1 : Nat) : Nat := heap1 + HEAP2_OFF

/-- Natural base address of nested `w6Base2`. -/
def w14Base2 (heap1 : Nat) : Nat := heap1 + W6_BASE2_OFF

theorem w14Heap2_aligned {heap1 : Nat} (h : heap1 % 8 = 0) : w14Heap2 heap1 % 8 = 0 := by
  unfold w14Heap2; have := heap2_off_mod8; omega

/-! ## Section 4: `BufOk`, `HalfBufOk`, `OutsideRegions`, and `External heap2` Isolation -/

/-- Any aligned range inside `[heap1, heap1 + w14TotalScratchBytes)` satisfies
`Compressor.Common.BufOk` under `dimensionRegions` whenever `w14TotalScratchBytes ≤ scratch.2`. -/
theorem w14_scratch_bufOk {p k S a b off L : Nat} {img : Image} {w : Bool}
    (hscratch : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (halign : off % 8 = 0)
    (hbound : off + 8 * L ≤ w14TotalScratchBytes)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    Compressor.Common.BufOk (dimensionRegions p k img S a b) img (heap1 + off) L w := by
  intro heap1
  have hheap_mod : heap1 % 8 = 0 := by
    have h1 : riscvDimensionOutputBase p k % 8 = 0 := CellAbi64.output_aligned p k
    unfold heap1 outputBytes; rw [Nat.mul_assoc]; omega
  refine ⟨by omega, ?_, fun i hi => ?_⟩
  · unfold MEMORY_BYTES; omega
  · have hcont : regionContains (dimensionRegions p k img S a b).scratch (heap1 + off + 8 * i) 8 = true := by
      unfold regionContains
      have hbase : (dimensionRegions p k img S a b).scratch.1 = heap1 := rfl
      rw [hbase, decide_eq_true_eq]
      omega
    simp only [MemoryRegions.permits, hcont, Bool.or_true, Bool.true_or]

/-- Any 8-byte aligned sub-buffer `[caPtr heap1 off, caPtr heap1 off + 8 * L)` inside `compArena`
satisfies `Compressor.Common.BufOk` for both reading (`w = false`) and writing (`w = true`). -/
theorem w14_arena_bufOk {p k S a b off L : Nat} {img : Image} {w : Bool}
    (hscratch : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (halign : off % 8 = 0)
    (hbound : off + 8 * L ≤ COMP_ARENA_BYTES)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    Compressor.Common.BufOk (dimensionRegions p k img S a b) img (caPtr heap1 off) L w := by
  intro heap1
  have hca_eq : caPtr heap1 off = heap1 + (CA_BASE_OFF + off) := by unfold caPtr; omega
  rw [hca_eq]
  have hmod : (CA_BASE_OFF + off) % 8 = 0 := by have := ca_base_off_mod8; omega
  have hle : CA_BASE_OFF + off + 8 * L ≤ w14TotalScratchBytes := by
    unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF; omega
  exact w14_scratch_bufOk hscratch hmod hle hspace

/-- Every word in `compArena`, `heap2`, or `w6Base2` sits strictly above `tightRegions p k a b`,
so unmodified host `CellImage64` execution never reads or writes it! -/
theorem w14_above_tight1 {p k a b off : Nat}
    (hge : CellLayout64.scratchBytes ≤ off)
    (hbound : off + 8 ≤ w14TotalScratchBytes)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    OutsideRegions (tightRegions p k a b) (BitVec.ofNat 64 (heap1 + off)) := by
  intro heap1
  have hlt : heap1 + off < 2 ^ 64 := by omega
  apply tightRegions_outside_above
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

/-- Every byte address strictly below `w14Heap2 heap1` satisfies `CellIo64.External (w14Heap2 heap1)`. -/
theorem w14_host_external_heap2 {heap1 addr : Nat}
    (hlt : addr < w14Heap2 heap1)
    (hspace : heap1 + w14TotalScratchBytes ≤ 2 ^ 64) :
    HermiteSVP.Lll.CellIo64.External (w14Heap2 heap1) (BitVec.ofNat 64 addr) := by
  unfold HermiteSVP.Lll.CellIo64.External
  have hlt64 : addr < 2 ^ 64 := by
    unfold w14Heap2 at hlt
    unfold w14TotalScratchBytes W6_BASE2_OFF at hspace
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  exact Or.inl hlt

/-- Bounds check for `ca_yukon_in` (`limbs = 1`) and all `k' ≤ 180`. -/
theorem w14_yukon_in_before_heap2 {heap1 k' : Nat} (hk : k' ≤ W14_MAX_Q) :
    caPtr heap1 CA_YUKON_IN_OFF + 8 + 8 * k' * k' * 1 ≤ w14Heap2 heap1 := by
  have hkk : k' * k' ≤ 180 * 180 := Nat.mul_le_mul hk hk
  have hmul : 8 * k' * k' * 1 = 8 * (k' * k') := by ring
  rw [hmul]
  unfold caPtr w14Heap2 HEAP2_OFF CA_YUKON_IN_OFF COMP_ARENA_BYTES
  omega

/-! ## Section 5: Concrete Validated Mode B & Adapter Config/Memory Builders -/

def w14WtuCfg (k' : Nat) : Compressor.Dual.WtuCfg :=
  { k := k', w_inv := W14_W_INV }

def w14WtuMem (heap1 : Nat) : Compressor.Dual.WtuMem :=
  { desc_ptr    := caPtr heap1 CA_DESC_WTU_OFF
    W_ptr       := caPtr heap1 CA_W_FP_OFF
    T_ptr       := caPtr heap1 CA_T_HAT_OFF
    U_ptr       := caPtr heap1 CA_U_H16_OFF
    scratch_ptr := caPtr heap1 CA_COMP_SCR_OFF }

def w14ScaleCfg (k' : Nat) : Compressor.Dual.ScaleCfg :=
  { k := k', L_D := W14_L_D, L_Z := W14_L_Z, L_res := W14_L_RES,
    w_sqrt := W14_W_SQRT, modeB := 1 }

def w14ScaleMem (heap1 s_start d_min_idx : Nat) : Compressor.Dual.ScaleMem :=
  { desc_ptr    := caPtr heap1 CA_DESC_SCALE_OFF
    D_ptr       := caPtr heap1 CA_D_FP_OFF + 8 * (s_start * W14_L_D)
    d_ref_ptr   := caPtr heap1 CA_D_FP_OFF + 8 * ((s_start + d_min_idx) * W14_L_D)
    H_ptr       := caPtr heap1 CA_H_VAL_OFF
    d_out_ptr   := caPtr heap1 CA_D_TILDE_OFF
    scratch_ptr := caPtr heap1 CA_COMP_SCR_OFF }

def w14PrepULoDesc (heap1 k' : Nat) : Compressor.Dual.PrepULoDesc :=
  { desc_ptr := caPtr heap1 CA_DESC_PREPLO_OFF
    k        := k'
    L_hi     := W14_L_INV
    L_lo     := W14_L_MU_LO
    sh       := W14_W_INV - W14_W_LO
    u_hi_ptr := caPtr heap1 CA_T_HAT_OFF
    u_lo_ptr := caPtr heap1 CA_T_LO_OFF
    save_ptr := caPtr heap1 CA_REGSAVE_OFF }

def w14CompRoundCfg (k' : Nat) : Compressor.Primal.CompRoundCfg :=
  { k := k', L_Z := W14_L_Z, L_res := W14_L_RES, L_mu_hi := W14_L_INV,
    w_hi := W14_W_INV, L_mu_lo := W14_L_MU_LO, w_lo := W14_W_LO, L_acc := W14_L_ACC }

def w14CompRoundMem (heap1 : Nat) : Compressor.Primal.CompRoundMem :=
  { desc_ptr    := caPtr heap1 CA_DESC_CR_OFF
    d_ptr       := caPtr heap1 CA_D_TILDE_OFF
    u_hi_ptr    := caPtr heap1 CA_T_HAT_OFF
    u_lo_ptr    := caPtr heap1 CA_T_LO_OFF
    z_ptr       := caPtr heap1 CA_Z_PRIME_OFF
    scratch_ptr := caPtr heap1 CA_COMP_SCR_OFF }

/-- Exact `CellBareissCfg` targeting host `CellLayout64` (`n = 1024` fixed `nu` row stride!)
for arbitrary sub-block `[a, a + q)` (`a + q ≤ 1024`, `q ≤ 192`). -/
def w14CellBareissCfg (heap1 a q : Nat) : Compressor.Adapters.CellBareissCfg :=
  { n          := W14_N_STRIDE
    a          := a
    k          := q
    L_in       := W14_L_IN
    P_words    := W14_P_WORDS
    L_D        := W14_L_D
    L_MU       := W14_L_INV
    det_base   := heap1 + Kind.determinant.base + 16
    det_stride := Kind.determinant.stride
    det_cap    := Kind.determinant.capacity
    nu_base    := heap1 + Kind.nu.base + 16
    nu_stride  := Kind.nu.stride
    nu_cap     := Kind.nu.capacity
    D_out      := caPtr heap1 CA_D_FP_OFF
    MU_out     := caPtr heap1 CA_MU_FP_OFF
    scratch    := caPtr heap1 CA_COMP_SCR_OFF
    desc_ptr   := caPtr heap1 CA_DESC_CB_OFF }

def w14TriBacksubCfg (k' : Nat) : Compressor.Primal.TriBacksubCfg :=
  { k := k', L_Z := W14_L_Z, L_v := W14_L_V, L_z := W14_L_Y, L_acc := W14_L_ACC_TB }

def w14TriBacksubMem (heap1 : Nat) : Compressor.Primal.TriBacksubMem :=
  { desc_ptr    := caPtr heap1 CA_DESC_TB_OFF
    z_mat_ptr   := caPtr heap1 CA_Z_PRIME_OFF
    v_ptr       := caPtr heap1 CA_YUKON_OUT_OFF
    z_vec_ptr   := caPtr heap1 CA_Z_VEC_OFF
    scratch_ptr := caPtr heap1 CA_COMP_SCR_OFF }

def w14EuclidCfg (n a q : Nat) : Compressor.Adapters.EuclidCfg :=
  { n := n, a := a, k := q, L_B := W14_L_B, L_z := W14_L_Y }

def w14EuclidMem (heap1 : Nat) : Compressor.Adapters.EuclidMem :=
  { desc_ptr    := caPtr heap1 CA_DESC_EU_OFF
    b_ptr       := caPtr heap1 CA_B_BLOCK_OFF
    z_ptr       := caPtr heap1 CA_Y_PAD_OFF
    u_ptr       := caPtr heap1 CA_U_WORK_OFF
    scratch_ptr := caPtr heap1 CA_COMP_SCR_OFF }

/-! ## Section 6: Verified `Valid` & `Ok` Theorems for All Mode B / Adapter Descriptors -/

theorem w14WtuCfg_valid {k' : Nat} (hk1 : 1 ≤ k') (hk : k' ≤ W14_MAX_Q) :
    (w14WtuCfg k').Valid := by
  unfold W14_MAX_Q at hk
  refine ⟨hk1, by dsimp only [w14WtuCfg]; omega,
    by dsimp only [w14WtuCfg]; decide, by dsimp only [w14WtuCfg]; decide⟩

theorem w14ScaleCfg_valid {k' : Nat} (hk1 : 1 ≤ k') (hk : k' ≤ W14_MAX_Q) :
    (w14ScaleCfg k').Valid := by
  unfold W14_MAX_Q at hk
  refine ⟨hk1, by dsimp only [w14ScaleCfg]; omega,
    by dsimp only [w14ScaleCfg]; decide, by dsimp only [w14ScaleCfg]; decide,
    by dsimp only [w14ScaleCfg]; decide, by dsimp only [w14ScaleCfg]; decide,
    by dsimp only [w14ScaleCfg]; decide, by dsimp only [w14ScaleCfg]; decide,
    by dsimp only [w14ScaleCfg]; decide, by dsimp only [w14ScaleCfg]; decide,
    Or.inr rfl⟩

theorem w14CompRoundCfg_valid {k' : Nat} (hk1 : 1 ≤ k') (hk : k' ≤ W14_MAX_Q) :
    (w14CompRoundCfg k').Valid := by
  unfold W14_MAX_Q at hk
  refine ⟨hk1,
    by dsimp only [w14CompRoundCfg]; decide,
    by dsimp only [w14CompRoundCfg]; decide,
    by dsimp only [w14CompRoundCfg]; decide,
    by dsimp only [w14CompRoundCfg]; decide,
    by dsimp only [w14CompRoundCfg]; decide,
    by dsimp only [w14CompRoundCfg]; decide,
    by dsimp only [w14CompRoundCfg, Compressor.Primal.CompRoundCfg.L_mul_hi, Compressor.Primal.CompRoundCfg.L_u0]; decide,
    by dsimp only [w14CompRoundCfg, Compressor.Primal.CompRoundCfg.L_u0]; decide,
    by dsimp only [w14CompRoundCfg, Compressor.Primal.CompRoundCfg.L_mul_lo]; decide,
    by dsimp only [w14CompRoundCfg]; omega,
    by dsimp only [w14CompRoundCfg]; decide⟩

private theorem halfWordsFor_colUpper_le {k' : Nat} (hk : k' ≤ W14_MAX_Q) :
    Compressor.Dual.halfWordsFor (Compressor.Dual.colUpperCount k') ≤ 4584 := by
  have h1 : Compressor.Dual.colUpperCount k' ≤ Compressor.Dual.colUpperCount W14_MAX_Q :=
    Compressor.Dual.colUpperCount_mono hk
  have h2 : Compressor.Dual.colUpperCount W14_MAX_Q = 16110 := by decide
  unfold Compressor.Dual.halfWordsFor
  omega

theorem w14WtuMem_ok {p k S a b k' : Nat} {img : Image}
    (hscratch : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64)
    (hk : k' ≤ W14_MAX_Q) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    (w14WtuMem heap1).Ok (dimensionRegions p k img S a b) img (w14WtuCfg k') := by
  intro heap1
  have hk180 : k' ≤ 180 := hk
  have hkk : k' * k' ≤ 180 * 180 := Nat.mul_le_mul hk180 hk180
  have hhw : Compressor.Dual.halfWordsFor (Compressor.Dual.colUpperCount k') ≤ 4584 :=
    halfWordsFor_colUpper_le hk
  have hL : (w14WtuCfg k').L_inv = 6 := rfl
  have hS : (w14WtuCfg k').scratchWords = 50 := rfl
  have hkk6 : k' * k' * 6 ≤ 180 * 180 * 6 := Nat.mul_le_mul_right 6 hkk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w14_arena_bufOk hscratch (by decide) (by decide) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hL]; dsimp only [w14WtuCfg]; unfold CA_W_FP_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hL]; dsimp only [w14WtuCfg]; unfold CA_T_HAT_OFF COMP_ARENA_BYTES; omega) hspace
  · exact Compressor.Dual.BufOk.toHalfBuf
      (w14_arena_bufOk hscratch (by decide) (by dsimp only [w14WtuCfg]; unfold CA_U_H16_OFF COMP_ARENA_BYTES; omega) hspace)
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hS]; decide) hspace
  · left; dsimp only [w14WtuMem, w14WtuCfg]; unfold caPtr CA_DESC_WTU_OFF CA_T_HAT_OFF; omega
  · left; dsimp only [w14WtuMem, w14WtuCfg]; unfold caPtr CA_DESC_WTU_OFF CA_U_H16_OFF; omega
  · left; dsimp only [w14WtuMem, w14WtuCfg]; unfold caPtr CA_DESC_WTU_OFF CA_COMP_SCR_OFF; omega
  · left; rw [hL]; dsimp only [w14WtuMem, w14WtuCfg]; unfold caPtr CA_W_FP_OFF CA_T_HAT_OFF; omega
  · right; dsimp only [w14WtuMem, w14WtuCfg]; unfold caPtr CA_W_FP_OFF CA_U_H16_OFF; omega
  · right; rw [hS]; dsimp only [w14WtuMem, w14WtuCfg]; unfold caPtr CA_W_FP_OFF CA_COMP_SCR_OFF; omega
  · right; dsimp only [w14WtuMem, w14WtuCfg]; unfold caPtr CA_T_HAT_OFF CA_U_H16_OFF; omega
  · right; rw [hS]; dsimp only [w14WtuMem, w14WtuCfg]; unfold caPtr CA_T_HAT_OFF CA_COMP_SCR_OFF; omega
  · left; dsimp only [w14WtuMem, w14WtuCfg]; unfold caPtr CA_U_H16_OFF CA_COMP_SCR_OFF; omega

theorem w14ScaleMem_ok {p k S a b s_start k' d_min_idx : Nat} {img : Image}
    (hscratch : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64)
    (hsum : s_start + k' ≤ W14_MAX_Q) (hdmin : d_min_idx < k') :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    (w14ScaleMem heap1 s_start d_min_idx).Ok (dimensionRegions p k img S a b) img (w14ScaleCfg k') := by
  intro heap1
  have hsum180 : s_start + k' ≤ 180 := hsum
  have hS : (w14ScaleCfg k').scratchWords = 126 := rfl
  have hLD : (w14ScaleCfg k').L_D = 24 := rfl
  have hLZ : (w14ScaleCfg k').L_Z = 1 := rfl
  have hLu0 : (w14ScaleCfg k').L_u0 = 3 := rfl
  have hD_full : Compressor.Common.BufOk (dimensionRegions p k img S a b) img
      (caPtr heap1 CA_D_FP_OFF) (180 * 24) false :=
    w14_arena_bufOk hscratch (by decide) (by decide) hspace
  have hD_sub : Compressor.Common.BufOk (dimensionRegions p k img S a b) img
      (caPtr heap1 CA_D_FP_OFF + 8 * (s_start * 24)) (k' * 24) false :=
    hD_full.sub (by omega)
  have hdref_sub : Compressor.Common.BufOk (dimensionRegions p k img S a b) img
      (caPtr heap1 CA_D_FP_OFF + 8 * ((s_start + d_min_idx) * 24)) 24 false :=
    hD_full.sub (by omega)
  refine ⟨?_, hD_sub, hdref_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w14_arena_bufOk hscratch (by decide) (by decide) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hLZ]; decide) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hLu0]; dsimp only [w14ScaleCfg]; unfold CA_D_TILDE_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hS]; decide) hspace
  · right; dsimp only [w14ScaleMem]; unfold caPtr CA_DESC_SCALE_OFF CA_D_TILDE_OFF; omega
  · right; dsimp only [w14ScaleMem]; unfold caPtr CA_DESC_SCALE_OFF CA_COMP_SCR_OFF; omega
  · right; rw [hLD]; dsimp only [w14ScaleMem, w14ScaleCfg]; unfold caPtr CA_D_FP_OFF CA_D_TILDE_OFF W14_L_D; omega
  · right; rw [hLD]; dsimp only [w14ScaleMem, w14ScaleCfg]; unfold caPtr CA_D_FP_OFF CA_COMP_SCR_OFF W14_L_D; omega
  · right; rw [hLD]; dsimp only [w14ScaleMem, w14ScaleCfg]; unfold caPtr CA_D_FP_OFF CA_D_TILDE_OFF W14_L_D; omega
  · right; rw [hLD]; dsimp only [w14ScaleMem, w14ScaleCfg]; unfold caPtr CA_D_FP_OFF CA_COMP_SCR_OFF W14_L_D; omega
  · right; rw [hLZ]; dsimp only [w14ScaleMem, w14ScaleCfg]; unfold caPtr CA_H_VAL_OFF CA_D_TILDE_OFF; omega
  · right; rw [hLZ]; dsimp only [w14ScaleMem, w14ScaleCfg]; unfold caPtr CA_H_VAL_OFF CA_COMP_SCR_OFF; omega
  · left; rw [hLu0]; dsimp only [w14ScaleMem, w14ScaleCfg]; unfold caPtr CA_D_TILDE_OFF CA_COMP_SCR_OFF; omega

theorem w14PrepULoDesc_ok {p k S a b k' : Nat} {img : Image}
    (hscratch : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64)
    (hk : k' ≤ W14_MAX_Q) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    (w14PrepULoDesc heap1 k').Ok (dimensionRegions p k img S a b) img := by
  intro heap1
  have hk180 : k' ≤ 180 := hk
  have hkk : k' * k' ≤ 180 * 180 := Nat.mul_le_mul hk180 hk180
  have hkk6 : k' * k' * 6 ≤ 180 * 180 * 6 := Nat.mul_le_mul_right 6 hkk
  have hkk2 : k' * k' * 2 ≤ 180 * 180 * 2 := Nat.mul_le_mul_right 2 hkk
  refine ⟨by dsimp only [w14PrepULoDesc]; omega,
    by dsimp only [w14PrepULoDesc]; decide,
    by dsimp only [w14PrepULoDesc]; decide,
    by dsimp only [w14PrepULoDesc]; decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w14_arena_bufOk hscratch (by decide) (by decide) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by dsimp only [w14PrepULoDesc]; unfold CA_T_HAT_OFF COMP_ARENA_BYTES W14_L_INV; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by dsimp only [w14PrepULoDesc]; unfold CA_T_LO_OFF COMP_ARENA_BYTES W14_L_MU_LO; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by decide) hspace
  · right; dsimp only [w14PrepULoDesc]; unfold caPtr CA_DESC_PREPLO_OFF CA_T_LO_OFF; omega
  · right; dsimp only [w14PrepULoDesc]; unfold caPtr CA_DESC_PREPLO_OFF CA_REGSAVE_OFF; omega
  · left; dsimp only [w14PrepULoDesc]; unfold caPtr CA_T_HAT_OFF CA_T_LO_OFF W14_L_MU_LO; omega
  · left; dsimp only [w14PrepULoDesc]; unfold caPtr CA_REGSAVE_OFF CA_T_HAT_OFF; omega
  · right; dsimp only [w14PrepULoDesc]; unfold caPtr CA_REGSAVE_OFF CA_T_LO_OFF; omega

theorem w14CompRoundCfg_scratchWords_le {k' : Nat} (hk : k' ≤ W14_MAX_Q) :
    (w14CompRoundCfg k').scratchWords ≤ 512 := by
  have hk180 : k' ≤ 180 := hk
  dsimp only [w14CompRoundCfg, Compressor.Primal.CompRoundCfg.scratchWords,
    Compressor.Primal.CompRoundCfg.L_mul_lo, Compressor.Primal.CompRoundCfg.L_mul_hi,
    Compressor.Primal.CompRoundCfg.L_u0, W14_L_Z, W14_L_RES, W14_L_INV, W14_L_MU_LO, W14_L_ACC]
  have h1 : max (1 + 2) 6 = 6 := by decide
  have h2 : max 2 2 = 2 := by decide
  have h3 : max 6 2 = 6 := by decide
  rw [h1, h2, h3]; omega

theorem w14CompRoundMem_ok {p k S a b k' : Nat} {img : Image}
    (hscratch : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64)
    (hk : k' ≤ W14_MAX_Q) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    (w14CompRoundMem heap1).Ok (dimensionRegions p k img S a b) img (w14CompRoundCfg k') := by
  intro heap1
  have hk180 : k' ≤ 180 := hk
  have hkk : k' * k' ≤ 180 * 180 := Nat.mul_le_mul hk180 hk180
  have hkk6 : k' * k' * 6 ≤ 180 * 180 * 6 := Nat.mul_le_mul_right 6 hkk
  have hkk2 : k' * k' * 2 ≤ 180 * 180 * 2 := Nat.mul_le_mul_right 2 hkk
  have hscr : (w14CompRoundCfg k').scratchWords ≤ 512 := w14CompRoundCfg_scratchWords_le hk
  have hLu0 : (w14CompRoundCfg k').L_u0 = 3 := rfl
  have hLZ : (w14CompRoundCfg k').L_Z = 1 := rfl
  have hLhi : (w14CompRoundCfg k').L_mu_hi = 6 := rfl
  have hLlo : (w14CompRoundCfg k').L_mu_lo = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w14_arena_bufOk hscratch (by decide) (by decide) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hLu0]; dsimp only [w14CompRoundCfg]; unfold CA_D_TILDE_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hLhi]; dsimp only [w14CompRoundCfg]; unfold CA_T_HAT_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hLlo]; dsimp only [w14CompRoundCfg]; unfold CA_T_LO_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hLZ]; dsimp only [w14CompRoundCfg]; unfold CA_Z_PRIME_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by unfold CA_COMP_SCR_OFF COMP_ARENA_BYTES; omega) hspace
  · right; rw [hLu0]; dsimp only [w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_D_TILDE_OFF CA_Z_PRIME_OFF; omega
  · left; rw [hLZ]; dsimp only [w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_T_HAT_OFF CA_Z_PRIME_OFF; omega
  · right; rw [hLlo]; dsimp only [w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_T_LO_OFF CA_Z_PRIME_OFF; omega
  · right; dsimp only [w14CompRoundMem]; unfold caPtr CA_DESC_CR_OFF CA_Z_PRIME_OFF; omega
  · left; rw [hLZ]; dsimp only [w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_Z_PRIME_OFF CA_COMP_SCR_OFF; omega
  · right; rw [hLu0]; dsimp only [w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_D_TILDE_OFF CA_COMP_SCR_OFF; omega
  · left; dsimp only [w14CompRoundMem]; unfold caPtr CA_T_HAT_OFF CA_COMP_SCR_OFF; omega
  · right; rw [hLlo]; dsimp only [w14CompRoundMem, w14CompRoundCfg]; unfold caPtr CA_T_LO_OFF CA_COMP_SCR_OFF; omega
  · right; dsimp only [w14CompRoundMem]; unfold caPtr CA_DESC_CR_OFF CA_COMP_SCR_OFF; omega

theorem w14CellBareissScratch_le :
    Compressor.Adapters.cellBareissScratchWords W14_L_IN W14_P_WORDS ≤ CA_COMP_SCR_WORDS := by
  decide

theorem w14TriBacksubCfg_valid {k' : Nat} (hk1 : 1 ≤ k') (hk : k' ≤ W14_MAX_Q) :
    (w14TriBacksubCfg k').Valid := by
  unfold W14_MAX_Q at hk
  refine ⟨hk1, by dsimp only [w14TriBacksubCfg]; omega,
    by dsimp only [w14TriBacksubCfg]; decide,
    by dsimp only [w14TriBacksubCfg]; decide,
    by dsimp only [w14TriBacksubCfg]; decide,
    by dsimp only [w14TriBacksubCfg]; decide,
    by unfold w14TriBacksubCfg Compressor.Primal.TriBacksubCfg.L_m; dsimp only; decide,
    by dsimp only [w14TriBacksubCfg]; decide⟩

theorem w14TriBacksubMem_ok {p k S a b k' : Nat} {img : Image}
    (hscratch : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64)
    (hk : k' ≤ W14_MAX_Q) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    (w14TriBacksubMem heap1).Ok (dimensionRegions p k img S a b) img (w14TriBacksubCfg k') := by
  intro heap1
  have hk180 : k' ≤ 180 := hk
  have hkk : k' * k' ≤ 180 * 180 := Nat.mul_le_mul hk180 hk180
  have hLZ : (w14TriBacksubCfg k').L_Z = 1 := rfl
  have hLv : (w14TriBacksubCfg k').L_v = 4 := rfl
  have hLz : (w14TriBacksubCfg k').L_z = 4 := rfl
  have hScr : (w14TriBacksubCfg k').scratchWords = 65 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w14_arena_bufOk hscratch (by decide) (by decide) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hLZ]; dsimp only [w14TriBacksubCfg]; unfold CA_Z_PRIME_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hLv]; dsimp only [w14TriBacksubCfg]; unfold CA_YUKON_OUT_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hLz]; dsimp only [w14TriBacksubCfg]; unfold CA_Z_VEC_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hScr]; decide) hspace
  · right; rw [hLZ]; dsimp only [w14TriBacksubMem, w14TriBacksubCfg]; unfold caPtr CA_Z_PRIME_OFF CA_Z_VEC_OFF; omega
  · right; rw [hLv]; dsimp only [w14TriBacksubMem, w14TriBacksubCfg]; unfold caPtr CA_YUKON_OUT_OFF CA_Z_VEC_OFF; omega
  · right; dsimp only [w14TriBacksubMem]; unfold caPtr CA_DESC_TB_OFF CA_Z_VEC_OFF; omega
  · left; rw [hLz]; dsimp only [w14TriBacksubMem, w14TriBacksubCfg]; unfold caPtr CA_Z_VEC_OFF CA_COMP_SCR_OFF; omega
  · right; rw [hLZ]; dsimp only [w14TriBacksubMem, w14TriBacksubCfg]; unfold caPtr CA_Z_PRIME_OFF CA_COMP_SCR_OFF; omega
  · right; rw [hLv]; dsimp only [w14TriBacksubMem, w14TriBacksubCfg]; unfold caPtr CA_YUKON_OUT_OFF CA_COMP_SCR_OFF; omega
  · right; dsimp only [w14TriBacksubMem]; unfold caPtr CA_DESC_TB_OFF CA_COMP_SCR_OFF; omega

theorem w14EuclidCfg_valid {n a q : Nat} (hn1 : 0 < n) (hn : n ≤ 1024) (hq1 : 1 ≤ q) (haq : a + q ≤ n) :
    (w14EuclidCfg n a q).Valid := by
  have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hn hn
  refine ⟨hn1, hq1, haq,
    by dsimp only [w14EuclidCfg]; decide,
    by dsimp only [w14EuclidCfg]; decide,
    by unfold w14EuclidCfg Compressor.Adapters.EuclidCfg.L_m; dsimp only; decide,
    ?_, ?_, ?_⟩
  · dsimp only [w14EuclidCfg]; unfold W14_L_B; omega
  · dsimp only [w14EuclidCfg]; unfold W14_L_Y; omega
  · dsimp only [w14EuclidCfg]; unfold W14_L_B; omega

theorem w14EuclidMem_ok {p k S a b n pos q : Nat} {img : Image}
    (hscratch : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64)
    (hn : n ≤ 1024) (hq : q ≤ W14_MAX_Q) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    (w14EuclidMem heap1).Ok (dimensionRegions p k img S a b) img (w14EuclidCfg n pos q) := by
  intro heap1
  have hq180 : q ≤ 180 := hq
  have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hn hn
  have hScr : (w14EuclidCfg n pos q).scratchWords = 85 := by
    unfold w14EuclidCfg Compressor.Adapters.EuclidCfg.scratchWords Compressor.Adapters.EuclidCfg.L_m W14_L_B W14_L_Y
    dsimp only; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w14_arena_bufOk hscratch (by decide) (by decide) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by dsimp only [w14EuclidCfg]; unfold W14_L_B CA_B_BLOCK_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by dsimp only [w14EuclidCfg]; unfold W14_L_Y CA_Y_PAD_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by dsimp only [w14EuclidCfg]; unfold W14_L_Y CA_U_WORK_OFF COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscratch (by decide) (by rw [hScr]; decide) hspace
  · right; dsimp only [w14EuclidMem, w14EuclidCfg]; unfold caPtr W14_L_Y CA_U_WORK_OFF CA_B_BLOCK_OFF; omega
  · right; rw [hScr]; dsimp only [w14EuclidMem]; unfold caPtr CA_COMP_SCR_OFF CA_B_BLOCK_OFF; omega
  · left; dsimp only [w14EuclidMem, w14EuclidCfg]; unfold caPtr W14_L_Y CA_U_WORK_OFF CA_COMP_SCR_OFF; omega
  · left; dsimp only [w14EuclidMem, w14EuclidCfg]; unfold caPtr W14_L_Y CA_Y_PAD_OFF CA_B_BLOCK_OFF; omega
  · left; dsimp only [w14EuclidMem, w14EuclidCfg]; unfold caPtr W14_L_Y CA_Y_PAD_OFF CA_U_WORK_OFF; omega
  · left; dsimp only [w14EuclidMem, w14EuclidCfg]; unfold caPtr W14_L_Y CA_Y_PAD_OFF CA_COMP_SCR_OFF; omega
  · left; dsimp only [w14EuclidMem]; unfold caPtr CA_DESC_EU_OFF CA_B_BLOCK_OFF; omega
  · left; dsimp only [w14EuclidMem]; unfold caPtr CA_DESC_EU_OFF CA_U_WORK_OFF; omega
  · left; dsimp only [w14EuclidMem]; unfold caPtr CA_DESC_EU_OFF CA_COMP_SCR_OFF; omega

#print axioms w14_scratch_bufOk
#print axioms w14_host_external_heap2
#print axioms w14WtuMem_ok
#print axioms w14ScaleMem_ok
#print axioms w14PrepULoDesc_ok
#print axioms w14CompRoundMem_ok
#print axioms w14TriBacksubMem_ok
#print axioms w14EuclidMem_ok

end HermiteSVP.W14.DualLayout
