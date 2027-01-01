import Submission.Compressor.Adapters.PrimalMegaCompress
import Submission.Compressor.Dual.ModeA

/-!
# Dual Mode A 2-Call `JALR` Compression Mega-Wrapper Core (`Compressor.Adapters.DualAMegaCore`)

Defines the single-call, zero-stack, 100%-relocatable `JALR x0, ra, 0` Dual Mode A
(Dual-to-Dual, ZERO matrix inversion!) compression bundle `dualACompressBundleCode`
(`1,173` RV64IM instructions), its configuration/memory descriptors
(`DualACompressCfg`, `DualACompressMem`), persistent driver invariant (`DACtx`, `DAInv`),
and verified Stages 0–3:
- Stage 0 (`da_prologue_spec`): save `ra, s0..s6` at `work_ptr[0..7]`, set `s6 = subDescPtr`.
- Stage 1 (`da_stage1_trim_spec`): optional `dualSelectSuffixCode` (`enable_trim ∈ {0,1}`)
  plus zero-copy active suffix pointers `D_act` & `mu_act` (`0` copy RAM!).
- Stage 2 (`da_stage2_cap_spec`): optional `biCopyCode + dualCapClampCode` (`enable_cap ∈ {0,1}`;
  host `D_base` remains 100% read-only!).
- Stage 3 (`da_stage3_ext_scale_spec`): `dualFindExtremumCode(findMin=0)` +
  `dualScalePrepCode(modeB=0)` → fixed-point `d_buf`.

Stages 4–6, the master `dualACompressJalr_spec`, and Mode A `JALR` lifts
(`dualALiftFromZJalr`, `dualALiftFromVJalr`) live in `Compressor.Adapters.DualAMega`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual

-- =====================================================================
-- Section 1: Dual Helper Lemmas & `codePreservesSp` Proofs
-- =====================================================================

theorem da_base_lt {base n : Nat} (hb : 0x1000 + 4 * (base + 1173) < 2 ^ 64) (hn : n ≤ 1173) :
    0x1000 + 4 * (base + n) < 2 ^ 64 := by omega

theorem da_base_add_lt {base a b : Nat} (hb : 0x1000 + 4 * (base + 1173) < 2 ^ 64) (hn : a + b ≤ 1173) :
    0x1000 + 4 * (base + a + b) < 2 ^ 64 := by omega

theorem da_sext12_64 : signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 := by decide
theorem da_sext12_192 : signExtend12 (192 : BitVec 12) = BitVec.ofNat 64 192 := by decide
theorem da_sext12_256 : signExtend12 (256 : BitVec 12) = BitVec.ofNat 64 256 := by decide

theorem dualSelectSuffixCode_preservesSp : codePreservesSp dualSelectSuffixCode = true := by
  unfold dualSelectSuffixCode
  exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
    (codePreservesSp_append (by decide) (by decide)) (by decide)) (by decide)) (by decide)

theorem biCopyCode_preservesSp : codePreservesSp biCopyCode = true := by decide
theorem dualCapClampCode_preservesSp : codePreservesSp dualCapClampCode = true := by decide

theorem dualScalePrepCode_preservesSp : codePreservesSp dualScalePrepCode = true := by
  unfold dualScalePrepCode
  exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
    (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
      (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
        (codePreservesSp_append (by decide) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)

theorem dualZeroPadCode_preservesSp : codePreservesSp dualZeroPadCode = true := by decide

theorem dualMatVecZTCode_preservesSp : codePreservesSp dualMatVecZTCode = true := by
  unfold dualMatVecZTCode
  exact codePreservesSp_append (codePreservesSp_append
    (codePreservesSp_append (by decide) (by decide)) (by decide)) (by decide)

theorem biCopyCode_length : biCopyCode.length = 10 := rfl

-- =====================================================================
-- Section 2: `DualACompressCfg`, `DualACompressMem`, & Bundle (`1,173` instrs)
-- =====================================================================

/-- Configuration parameters for the single-call `dualACompressJalr` mega-wrapper
operating zero-copy on host window `[a, a + k)` inside an `n × n` Cholesky table. -/
structure DualACompressCfg where
  n           : Nat
  a           : Nat
  k           : Nat
  enable_trim : Nat
  enable_cap  : Nat
  enable_ulo  : Nat
  L_D         : Nat
  L_Z         : Nat
  L_res       : Nat
  w_sqrt      : Nat
  L_mu_hi     : Nat
  w_hi        : Nat
  L_mu_lo     : Nat
  w_lo        : Nat
  L_acc       : Nat
  L_out       : Nat
  deriving DecidableEq, Repr

namespace DualACompressCfg

abbrev L_u0 (c : DualACompressCfg) : Nat := c.L_Z + c.L_res

def scaleCfg (c : DualACompressCfg) (k_out : Nat) : ScaleCfg :=
  { k := k_out, L_D := c.L_D, L_Z := c.L_Z, L_res := c.L_res, w_sqrt := c.w_sqrt, modeB := 0 }

def crCfg (c : DualACompressCfg) (k_out : Nat) : CompRoundStridedCfg :=
  { base := { k := k_out, L_Z := c.L_Z, L_res := c.L_res, L_mu_hi := c.L_mu_hi,
              w_hi := c.w_hi, L_mu_lo := c.L_mu_lo, w_lo := c.w_lo, L_acc := c.L_acc }
    row_stride_hi := c.n
    row_stride_lo := if c.enable_ulo = 0 then c.n else k_out }

def subScratchWords (c : DualACompressCfg) : Nat :=
  max (c.scaleCfg c.k).scratchWords (c.crCfg c.k).scratchWords

/-- Total 64-bit words required at `work_ptr`: `32` driver/sub-descriptor/save words
(`8` regSave + `16` sub-desc + `8` sub-regSave) plus peak reusable sub-kernel scratch. -/
def workWords (c : DualACompressCfg) : Nat :=
  32 + c.subScratchWords

structure Valid (c : DualACompressCfg) : Prop where
  hk_pos      : 1 ≤ c.k
  hak_le_n    : c.a + c.k ≤ c.n
  hn_bound    : c.n ≤ 2 ^ 15
  htrim_flag  : c.enable_trim = 0 ∨ c.enable_trim = 1
  hcap_flag   : c.enable_cap = 0 ∨ c.enable_cap = 1
  hulo_flag   : c.enable_ulo = 0 ∨ c.enable_ulo = 1
  hLD_pos     : 1 ≤ c.L_D
  hLD_bound   : c.L_D < 2 ^ 12
  hLZ_pos     : 1 ≤ c.L_Z
  hLZ_bound   : c.L_Z < 2 ^ 12
  hLres_pos   : 1 ≤ c.L_res
  hLres_bound : c.L_res < 2 ^ 12
  hw_pos      : 1 ≤ c.w_sqrt
  hw_le       : c.w_sqrt ≤ c.L_res
  hLhi_pos    : 1 ≤ c.L_mu_hi
  hLlo_pos    : 1 ≤ c.L_mu_lo
  hwhi_le     : c.w_hi ≤ c.L_mu_hi
  hwlo_le     : c.w_lo ≤ c.L_mu_lo
  hwlo_fit    : c.w_lo + c.L_u0 ≤ c.L_acc
  hLacc_ge    : 2 * max c.L_res c.L_mu_lo ≤ c.L_acc
  hL_sum      : c.L_Z + c.L_res + c.L_mu_hi + c.L_mu_lo + c.L_acc < 2 ^ 19
  hLout_ge    : c.L_Z ≤ c.L_out
  hLout_bound : c.L_out < 2 ^ 18
  htrim_prod  : c.enable_trim = 1 → c.k * c.k * (64 * c.L_D * 2 ^ 24) < 2 ^ 64
  hulo0_eq    : c.enable_ulo = 0 → c.L_mu_lo = c.L_mu_hi ∧ c.w_lo = c.w_hi
  hulo1_fit   : c.enable_ulo = 1 → c.w_lo ≤ c.w_hi ∧ (c.w_hi - c.w_lo) + c.L_mu_lo ≤ c.L_mu_hi

theorem Valid.scale_valid {c : DualACompressCfg} (h : c.Valid) {k_out : Nat}
    (h1 : 1 ≤ k_out) (h2 : k_out ≤ c.k) : (c.scaleCfg k_out).Valid := by
  have := h.hak_le_n; have := h.hn_bound
  exact ⟨h1, by dsimp only [scaleCfg]; omega, h.hLD_pos, h.hLD_bound, h.hLZ_pos, h.hLZ_bound,
    h.hLres_pos, h.hLres_bound, h.hw_pos, h.hw_le, Or.inl rfl⟩

theorem Valid.cr_valid {c : DualACompressCfg} (h : c.Valid) {k_out : Nat}
    (h1 : 1 ≤ k_out) (h2 : k_out ≤ c.k) : (c.crCfg k_out).Valid := by
  have hkn : k_out ≤ c.n := by have := h.hak_le_n; omega
  have hnb := h.hn_bound; have hLs := h.hL_sum
  have hwhi_fit : c.w_hi + (c.L_Z + c.L_res) ≤ 2 * max (c.L_Z + c.L_res) c.L_mu_hi := by
    have hle1 : c.L_Z + c.L_res ≤ max (c.L_Z + c.L_res) c.L_mu_hi := le_max_left _ _
    have hle2 : c.L_mu_hi ≤ max (c.L_Z + c.L_res) c.L_mu_hi := le_max_right _ _
    have := h.hwhi_le; omega
  refine ⟨⟨h1, h.hLZ_pos, h.hLres_pos, h.hLhi_pos, h.hLlo_pos, h.hwhi_le, h.hwlo_le,
    hwhi_fit, h.hwlo_fit, h.hLacc_ge, by dsimp only [crCfg]; omega, by dsimp only [crCfg]; omega⟩,
    hkn, by dsimp only [crCfg]; omega, ?_, ?_⟩
  · dsimp only [crCfg, CompRoundStridedCfg.k]; split_ifs <;> omega
  · dsimp only [crCfg]; split_ifs <;> omega

theorem crCfg_scratch_le {c : DualACompressCfg} {k_out : Nat} (hle : k_out ≤ c.k) :
    (c.crCfg k_out).scratchWords ≤ (c.crCfg c.k).scratchWords := by
  unfold CompRoundStridedCfg.scratchWords crCfg
  dsimp only [CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_res,
    CompRoundStridedCfg.L_mu_hi, CompRoundStridedCfg.L_mu_lo, CompRoundStridedCfg.L_acc,
    CompRoundStridedCfg.L_u0, CompRoundStridedCfg.L_mul_hi, CompRoundStridedCfg.L_mul_lo,
    CompRoundCfg.L_u0, CompRoundCfg.L_mul_hi, CompRoundCfg.L_mul_lo]
  have := Nat.mul_le_mul_right (max c.L_res c.L_mu_lo) hle
  omega

theorem scaleCfg_scratch_eq (c : DualACompressCfg) (k_out : Nat) :
    (c.scaleCfg k_out).scratchWords = (c.scaleCfg c.k).scratchWords := rfl

end DualACompressCfg

/-- Memory pointers for `dualACompressJalrCode` (`27`-dword descriptor at `desc_ptr`). -/
structure DualACompressMem where
  desc_ptr     : Nat
  D_base       : Nat
  MU_base      : Nat
  tau_sq_ptr   : Nat
  H_ptr        : Nat
  d_cap_buf    : Nat
  d_buf        : Nat
  u_lo_buf     : Nat
  z_buf        : Nat
  yukon_in_ptr : Nat
  log_buf      : Nat
  work_ptr     : Nat
  deriving DecidableEq, Repr

namespace DualACompressMem

abbrev subDescPtr (m : DualACompressMem) : Nat := m.work_ptr + 64
abbrev regSavePtr (m : DualACompressMem) : Nat := m.work_ptr + 192
abbrev subScrPtr  (m : DualACompressMem) : Nat := m.work_ptr + 256

/-- Every byte potentially modified by `dualACompressJalrCode`:
host `D_base`, `MU_base`, `tau_sq_ptr`, `H_ptr`, `desc_ptr` are strictly read-only, AND
optional buffers (`log_buf`, `d_cap_buf`, `u_lo_buf`) are untouched when their flags are `0`! -/
def ModRange (c : DualACompressCfg) (m : DualACompressMem) (a : Nat) : Prop :=
  (c.enable_trim = 1 ∧ InRange a m.log_buf (m.log_buf + 8 * c.k)) ∨
  (c.enable_cap = 1 ∧ InRange a m.d_cap_buf (m.d_cap_buf + 8 * (c.k * c.L_D))) ∨
  InRange a m.d_buf (m.d_buf + 8 * (c.k * c.L_u0)) ∨
  (c.enable_ulo = 1 ∧ InRange a m.u_lo_buf (m.u_lo_buf + 8 * (c.k * c.k * c.L_mu_lo))) ∨
  InRange a m.z_buf (m.z_buf + 8 * (c.k * c.k * c.L_Z)) ∨
  InRange a m.yukon_in_ptr (m.yukon_in_ptr + 8 * (1 + c.k * c.k * c.L_out)) ∨
  InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)

structure DescMatches (c : DualACompressCfg) (m : DualACompressMem) (s : State) : Prop where
  hn        : rdW s (m.desc_ptr + 0)   = BitVec.ofNat 64 c.n
  ha        : rdW s (m.desc_ptr + 8)   = BitVec.ofNat 64 c.a
  hk        : rdW s (m.desc_ptr + 16)  = BitVec.ofNat 64 c.k
  htrim     : rdW s (m.desc_ptr + 24)  = BitVec.ofNat 64 c.enable_trim
  hcap      : rdW s (m.desc_ptr + 32)  = BitVec.ofNat 64 c.enable_cap
  hulo      : rdW s (m.desc_ptr + 40)  = BitVec.ofNat 64 c.enable_ulo
  hLD       : rdW s (m.desc_ptr + 48)  = BitVec.ofNat 64 c.L_D
  hLZ       : rdW s (m.desc_ptr + 56)  = BitVec.ofNat 64 c.L_Z
  hLres     : rdW s (m.desc_ptr + 64)  = BitVec.ofNat 64 c.L_res
  hwsqrt    : rdW s (m.desc_ptr + 72)  = BitVec.ofNat 64 c.w_sqrt
  hLhi      : rdW s (m.desc_ptr + 80)  = BitVec.ofNat 64 c.L_mu_hi
  hwhi      : rdW s (m.desc_ptr + 88)  = BitVec.ofNat 64 c.w_hi
  hLlo      : rdW s (m.desc_ptr + 96)  = BitVec.ofNat 64 c.L_mu_lo
  hwlo      : rdW s (m.desc_ptr + 104) = BitVec.ofNat 64 c.w_lo
  hLacc     : rdW s (m.desc_ptr + 112) = BitVec.ofNat 64 c.L_acc
  hLout     : rdW s (m.desc_ptr + 120) = BitVec.ofNat 64 c.L_out
  hD_base   : rdW s (m.desc_ptr + 128) = BitVec.ofNat 64 m.D_base
  hMU_base  : rdW s (m.desc_ptr + 136) = BitVec.ofNat 64 m.MU_base
  htau_ptr  : rdW s (m.desc_ptr + 144) = BitVec.ofNat 64 m.tau_sq_ptr
  hH_ptr    : rdW s (m.desc_ptr + 152) = BitVec.ofNat 64 m.H_ptr
  hdcap_buf : rdW s (m.desc_ptr + 160) = BitVec.ofNat 64 m.d_cap_buf
  hd_buf    : rdW s (m.desc_ptr + 168) = BitVec.ofNat 64 m.d_buf
  hulo_buf  : rdW s (m.desc_ptr + 176) = BitVec.ofNat 64 m.u_lo_buf
  hz_buf    : rdW s (m.desc_ptr + 184) = BitVec.ofNat 64 m.z_buf
  hyukon    : rdW s (m.desc_ptr + 192) = BitVec.ofNat 64 m.yukon_in_ptr
  hlog_buf  : rdW s (m.desc_ptr + 200) = BitVec.ofNat 64 m.log_buf
  hwork_ptr : rdW s (m.desc_ptr + 208) = BitVec.ofNat 64 m.work_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : DualACompressCfg) (m : DualACompressMem) : Prop where
  hdesc        : BufOk regions image m.desc_ptr 27 false
  hD           : BufOk regions image m.D_base (c.n * c.L_D) false
  hMU          : BufOk regions image m.MU_base (c.n * c.n * c.L_mu_hi) false
  htau         : c.enable_cap = 1 → BufOk regions image m.tau_sq_ptr c.L_D false
  hH           : BufOk regions image m.H_ptr c.L_Z false
  hdcap        : c.enable_cap = 1 → BufOk regions image m.d_cap_buf (c.k * c.L_D) true
  hd           : BufOk regions image m.d_buf (c.k * c.L_u0) true
  hulo         : c.enable_ulo = 1 → BufOk regions image m.u_lo_buf (c.k * c.k * c.L_mu_lo) true
  hz           : BufOk regions image m.z_buf (c.k * c.k * c.L_Z) true
  hyukon       : BufOk regions image m.yukon_in_ptr (1 + c.k * c.k * c.L_out) true
  hlog         : c.enable_trim = 1 → BufOk regions image m.log_buf c.k true
  hwork        : BufOk regions image m.work_ptr c.workWords true
  -- Read-only inputs disjoint from all mutable buffers
  hro_desc     : ∀ a, InRange a m.desc_ptr (m.desc_ptr + 216) → ¬m.ModRange c a
  hro_D        : ∀ a, InRange a m.D_base (m.D_base + 8 * (c.n * c.L_D)) → ¬m.ModRange c a
  hro_MU       : ∀ a, InRange a m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) → ¬m.ModRange c a
  hro_tau      : c.enable_cap = 1 → ∀ a, InRange a m.tau_sq_ptr (m.tau_sq_ptr + 8 * c.L_D) → ¬m.ModRange c a
  hro_H        : ∀ a, InRange a m.H_ptr (m.H_ptr + 8 * c.L_Z) → ¬m.ModRange c a
  -- Pairwise disjointness among simultaneously live mutable buffers
  hdisj_log_w  : c.enable_trim = 1 → CompRoundMem.Disj m.log_buf (8 * c.k) m.work_ptr (8 * c.workWords)
  hdisj_dcap_d : c.enable_cap = 1 → CompRoundMem.Disj m.d_cap_buf (8 * (c.k * c.L_D)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_dcap_w : c.enable_cap = 1 → CompRoundMem.Disj m.d_cap_buf (8 * (c.k * c.L_D)) m.work_ptr (8 * c.workWords)
  hdisj_d_w    : CompRoundMem.Disj m.d_buf (8 * (c.k * c.L_u0)) m.work_ptr (8 * c.workWords)
  hdisj_ulo_d  : c.enable_ulo = 1 → CompRoundMem.Disj m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_ulo_w  : c.enable_ulo = 1 → CompRoundMem.Disj m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo)) m.work_ptr (8 * c.workWords)
  hdisj_z_d    : CompRoundMem.Disj m.z_buf (8 * (c.k * c.k * c.L_Z)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_z_ulo  : c.enable_ulo = 1 → CompRoundMem.Disj m.z_buf (8 * (c.k * c.k * c.L_Z)) m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo))
  hdisj_z_w    : CompRoundMem.Disj m.z_buf (8 * (c.k * c.k * c.L_Z)) m.work_ptr (8 * c.workWords)
  hdisj_yk_z   : CompRoundMem.Disj m.yukon_in_ptr (8 * (1 + c.k * c.k * c.L_out)) m.z_buf (8 * (c.k * c.k * c.L_Z))
  hdisj_yk_w   : CompRoundMem.Disj m.yukon_in_ptr (8 * (1 + c.k * c.k * c.L_out)) m.work_ptr (8 * c.workWords)

end DualACompressMem

-- Sub-kernel offsets inside `dualACompressBundleCode` (total `1,173` instrs)
def daOffSel    : Nat := 152
def daOffCopy   : Nat := 266
def daOffCap    : Nat := 276
def daOffExt    : Nat := 304
def daOffScale  : Nat := 337
def daOffPrepLo : Nat := 703
def daOffCR     : Nat := 769
def daOffYukon  : Nat := 1138

-- Block 0: Prologue (`0..13`, 14 instrs)
def daPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (208 : BitVec 12))          -- 0:  work_ptr
  , .base (.SD   .x5  .x1  (0   : BitVec 12))          -- 1:  save ra
  , .base (.SD   .x5  .x8  (8   : BitVec 12))          -- 2:  save s0
  , .base (.SD   .x5  .x9  (16  : BitVec 12))          -- 3:  save s1
  , .base (.SD   .x5  .x18 (24  : BitVec 12))          -- 4:  save s2
  , .base (.SD   .x5  .x19 (32  : BitVec 12))          -- 5:  save s3
  , .base (.SD   .x5  .x20 (40  : BitVec 12))          -- 6:  save s4
  , .base (.SD   .x5  .x21 (48  : BitVec 12))          -- 7:  save s5
  , .base (.SD   .x5  .x22 (56  : BitVec 12))          -- 8:  save s6
  , .base (.ADDI .x8  .x10 (0   : BitVec 12))          -- 9:  s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0   : BitVec 12))          -- 10: s1 = work_ptr
  , .base (.LD   .x18 .x8  (16  : BitVec 12))          -- 11: s2 = k
  , .base (.ADDI .x19 .x0  (0   : BitVec 12))          -- 12: s3 = s0_rel = 0
  , .base (.ADDI .x22 .x9  (64  : BitVec 12))          -- 13: s6 = subDescPtr = work_ptr + 64
  ]

-- Block 1: Optional `dualSelectSuffixCode` + zero-copy active pointers (`14..42`, 29 instrs)
def daTrimCode : List Instruction :=
  [ .base (.LD   .x5  .x8  (24  : BitVec 12))          -- 14: enable_trim
  , .base (.BEQ  .x5  .x0  (relBranchOff 15 28))       -- 15: if 0 goto 28
  , .base (.LD   .x5  .x8  (8   : BitVec 12))          -- 16: a
  , .base (.LD   .x11 .x8  (48  : BitVec 12))          -- 17: L_D
  , .base (.MUL  .x5  .x5  .x11)                       -- 18: a * L_D
  , .base (.SLLI .x5  .x5  (3#6))                      -- 19: 8 * a * L_D
  , .base (.LD   .x6  .x8  (128 : BitVec 12))          -- 20: D_base
  , .base (.ADD  .x10 .x6  .x5)                        -- 21: D_sub
  , .base (.ADDI .x12 .x18 (0   : BitVec 12))          -- 22: k
  , .base (.LD   .x13 .x8  (200 : BitVec 12))          -- 23: log_buf
  , .base (.ADDI .x14 .x9  (192 : BitVec 12))          -- 24: regSavePtr
  , .base (.JAL  .x1  (relJalOff 25 daOffSel))         -- 25: call dualSelectSuffix
  , .base (.ADDI .x19 .x10 (0   : BitVec 12))          -- 26: s3 = s0_rel
  , .base (.ADDI .x18 .x11 (0   : BitVec 12))          -- 27: s2 = k_out
  , .base (.LD   .x5  .x8  (8   : BitVec 12))          -- 28: a
  , .base (.ADD  .x5  .x5  .x19)                       -- 29: a_act = a + s0_rel
  , .base (.LD   .x6  .x8  (48  : BitVec 12))          -- 30: L_D
  , .base (.MUL  .x6  .x5  .x6)                        -- 31: a_act * L_D
  , .base (.SLLI .x6  .x6  (3#6))                      -- 32: 8 * a_act * L_D
  , .base (.LD   .x7  .x8  (128 : BitVec 12))          -- 33: D_base
  , .base (.ADD  .x20 .x7  .x6)                        -- 34: s4 = D_act
  , .base (.LD   .x6  .x8  (0   : BitVec 12))          -- 35: n
  , .base (.MUL  .x6  .x5  .x6)                        -- 36: a_act * n
  , .base (.ADD  .x6  .x6  .x5)                        -- 37: a_act * n + a_act
  , .base (.LD   .x7  .x8  (80  : BitVec 12))          -- 38: L_mu_hi
  , .base (.MUL  .x6  .x6  .x7)                        -- 39: (a_act * n + a_act) * L_mu_hi
  , .base (.SLLI .x6  .x6  (3#6))                      -- 40: * 8
  , .base (.LD   .x7  .x8  (136 : BitVec 12))          -- 41: MU_base
  , .base (.ADD  .x21 .x7  .x6)                        -- 42: s5 = mu_act
  ]

-- Block 2: Optional `biCopy + dualCapClamp` (`43..55`, 13 instrs)
def daCapCode : List Instruction :=
  [ .base (.LD   .x5  .x8  (32  : BitVec 12))          -- 43: enable_cap
  , .base (.BEQ  .x5  .x0  (relBranchOff 44 56))       -- 44: if 0 goto 56
  , .base (.LD   .x10 .x8  (160 : BitVec 12))          -- 45: d_cap_buf
  , .base (.ADDI .x11 .x20 (0   : BitVec 12))          -- 46: D_act
  , .base (.LD   .x5  .x8  (48  : BitVec 12))          -- 47: L_D
  , .base (.MUL  .x12 .x18 .x5)                        -- 48: k_out * L_D
  , .base (.JAL  .x1  (relJalOff 49 daOffCopy))        -- 49: call biCopy
  , .base (.LD   .x20 .x8  (160 : BitVec 12))          -- 50: s4 = d_cap_buf
  , .base (.ADDI .x10 .x20 (0   : BitVec 12))          -- 51: R_ptr = d_cap_buf
  , .base (.LD   .x11 .x8  (144 : BitVec 12))          -- 52: tau_sq_ptr
  , .base (.ADDI .x12 .x18 (0   : BitVec 12))          -- 53: k_out
  , .base (.LD   .x13 .x8  (48  : BitVec 12))          -- 54: L_D
  , .base (.JAL  .x1  (relJalOff 55 daOffCap))         -- 55: call dualCapClamp
  ]

-- Block 3: `dualFindExtremum(0)` + `dualScalePrep(modeB=0)` (`56..80`, 25 instrs)
def daExtScaleCode : List Instruction :=
  [ .base (.ADDI .x10 .x20 (0   : BitVec 12))          -- 56: d_use
  , .base (.ADDI .x11 .x18 (0   : BitVec 12))          -- 57: k_out
  , .base (.LD   .x12 .x8  (48  : BitVec 12))          -- 58: L_D
  , .base (.ADDI .x13 .x0  (0   : BitVec 12))          -- 59: findMin = 0 (max)
  , .base (.JAL  .x1  (relJalOff 60 daOffExt))         -- 60: call dualFindExtremum -> x11 = d_max_ptr
  , .base (.SD   .x22 .x18 (0   : BitVec 12))          -- 61: sub[0] = k_out
  , .base (.LD   .x5  .x8  (48  : BitVec 12))          -- 62: L_D
  , .base (.SD   .x22 .x5  (8   : BitVec 12))          -- 63: sub[1] = L_D
  , .base (.LD   .x5  .x8  (56  : BitVec 12))          -- 64: L_Z
  , .base (.SD   .x22 .x5  (16  : BitVec 12))          -- 65: sub[2] = L_Z
  , .base (.LD   .x5  .x8  (64  : BitVec 12))          -- 66: L_res
  , .base (.SD   .x22 .x5  (24  : BitVec 12))          -- 67: sub[3] = L_res
  , .base (.LD   .x5  .x8  (72  : BitVec 12))          -- 68: w_sqrt
  , .base (.SD   .x22 .x5  (32  : BitVec 12))          -- 69: sub[4] = w_sqrt
  , .base (.SD   .x22 .x0  (40  : BitVec 12))          -- 70: sub[5] = 0 (modeB = 0)
  , .base (.SD   .x22 .x20 (48  : BitVec 12))          -- 71: sub[6] = d_use
  , .base (.SD   .x22 .x11 (56  : BitVec 12))          -- 72: sub[7] = d_max_ptr
  , .base (.LD   .x5  .x8  (152 : BitVec 12))          -- 73: H_ptr
  , .base (.SD   .x22 .x5  (64  : BitVec 12))          -- 74: sub[8] = H_ptr
  , .base (.LD   .x5  .x8  (168 : BitVec 12))          -- 75: d_buf
  , .base (.SD   .x22 .x5  (72  : BitVec 12))          -- 76: sub[9] = d_buf
  , .base (.ADDI .x5  .x9  (256 : BitVec 12))          -- 77: subScrPtr = work_ptr + 256
  , .base (.SD   .x22 .x5  (80  : BitVec 12))          -- 78: sub[10] = subScrPtr
  , .base (.ADDI .x10 .x22 (0   : BitVec 12))          -- 79: a0 = subDescPtr
  , .base (.JAL  .x1  (relJalOff 80 daOffScale))       -- 80: call dualScalePrep
  ]

-- Block 4: Optional `dualPrepULoStridedCode` (`81..100`, 20 instrs)
def daULoCode : List Instruction :=
  [ .base (.LD   .x5  .x8  (40  : BitVec 12))          -- 81: enable_ulo
  , .base (.BEQ  .x5  .x0  (relBranchOff 82 101))      -- 82: if 0 goto 101
  , .base (.SD   .x22 .x18 (0   : BitVec 12))          -- 83: sub[0] = k_out
  , .base (.LD   .x5  .x8  (80  : BitVec 12))          -- 84: L_mu_hi
  , .base (.SD   .x22 .x5  (8   : BitVec 12))          -- 85: sub[1] = L_mu_hi
  , .base (.LD   .x5  .x8  (96  : BitVec 12))          -- 86: L_mu_lo
  , .base (.SD   .x22 .x5  (16  : BitVec 12))          -- 87: sub[2] = L_mu_lo
  , .base (.LD   .x5  .x8  (88  : BitVec 12))          -- 88: w_hi
  , .base (.LD   .x6  .x8  (104 : BitVec 12))          -- 89: w_lo
  , .base (.SUB  .x5  .x5  .x6)                        -- 90: sh = w_hi - w_lo
  , .base (.SD   .x22 .x5  (24  : BitVec 12))          -- 91: sub[3] = sh
  , .base (.SD   .x22 .x21 (32  : BitVec 12))          -- 92: sub[4] = mu_act
  , .base (.LD   .x5  .x8  (176 : BitVec 12))          -- 93: u_lo_buf
  , .base (.SD   .x22 .x5  (40  : BitVec 12))          -- 94: sub[5] = u_lo_buf
  , .base (.ADDI .x5  .x9  (192 : BitVec 12))          -- 95: regSavePtr = work_ptr + 192
  , .base (.SD   .x22 .x5  (48  : BitVec 12))          -- 96: sub[6] = regSavePtr
  , .base (.LD   .x5  .x8  (0   : BitVec 12))          -- 97: n
  , .base (.SD   .x22 .x5  (56  : BitVec 12))          -- 98: sub[7] = n
  , .base (.ADDI .x10 .x22 (0   : BitVec 12))          -- 99: a0 = subDescPtr
  , .base (.JAL  .x1  (relJalOff 100 daOffPrepLo))     -- 100: call dualPrepULoStrided
  ]

-- Block 5: `compRoundTriStridedCode` (`101..134`, 34 instrs)
def daCompRoundCode : List Instruction :=
  [ .base (.SD   .x22 .x18 (0   : BitVec 12))          -- 101: sub[0] = k_out
  , .base (.LD   .x5  .x8  (56  : BitVec 12))          -- 102: L_Z
  , .base (.SD   .x22 .x5  (8   : BitVec 12))          -- 103: sub[1] = L_Z
  , .base (.LD   .x5  .x8  (64  : BitVec 12))          -- 104: L_res
  , .base (.SD   .x22 .x5  (16  : BitVec 12))          -- 105: sub[2] = L_res
  , .base (.LD   .x5  .x8  (80  : BitVec 12))          -- 106: L_mu_hi
  , .base (.SD   .x22 .x5  (24  : BitVec 12))          -- 107: sub[3] = L_mu_hi
  , .base (.LD   .x5  .x8  (88  : BitVec 12))          -- 108: w_hi
  , .base (.SD   .x22 .x5  (32  : BitVec 12))          -- 109: sub[4] = w_hi
  , .base (.LD   .x5  .x8  (96  : BitVec 12))          -- 110: L_mu_lo
  , .base (.SD   .x22 .x5  (40  : BitVec 12))          -- 111: sub[5] = L_mu_lo
  , .base (.LD   .x5  .x8  (104 : BitVec 12))          -- 112: w_lo
  , .base (.SD   .x22 .x5  (48  : BitVec 12))          -- 113: sub[6] = w_lo
  , .base (.LD   .x5  .x8  (112 : BitVec 12))          -- 114: L_acc
  , .base (.SD   .x22 .x5  (56  : BitVec 12))          -- 115: sub[7] = L_acc
  , .base (.LD   .x5  .x8  (168 : BitVec 12))          -- 116: d_buf
  , .base (.SD   .x22 .x5  (64  : BitVec 12))          -- 117: sub[8] = d_buf
  , .base (.SD   .x22 .x21 (72  : BitVec 12))          -- 118: sub[9] = mu_act
  , .base (.LD   .x5  .x8  (184 : BitVec 12))          -- 119: z_buf
  , .base (.SD   .x22 .x5  (88  : BitVec 12))          -- 120: sub[11] = z_buf
  , .base (.ADDI .x5  .x9  (256 : BitVec 12))          -- 121: subScrPtr
  , .base (.SD   .x22 .x5  (96  : BitVec 12))          -- 122: sub[12] = subScrPtr
  , .base (.LD   .x5  .x8  (0   : BitVec 12))          -- 123: n
  , .base (.SD   .x22 .x5  (104 : BitVec 12))          -- 124: sub[13] = n
  , .base (.LD   .x6  .x8  (40  : BitVec 12))          -- 125: enable_ulo
  , .base (.BNE  .x6  .x0  (relBranchOff 126 130))     -- 126: if != 0 goto 130
  , .base (.SD   .x22 .x21 (80  : BitVec 12))          -- 127: sub[10] = mu_act
  , .base (.SD   .x22 .x5  (112 : BitVec 12))          -- 128: sub[14] = n
  , .base (.JAL  .x0  (relJalOff 129 133))             -- 129: goto 133
  , .base (.LD   .x5  .x8  (176 : BitVec 12))          -- 130: u_lo_buf
  , .base (.SD   .x22 .x5  (80  : BitVec 12))          -- 131: sub[10] = u_lo_buf
  , .base (.SD   .x22 .x18 (112 : BitVec 12))          -- 132: sub[14] = k_out
  , .base (.ADDI .x10 .x22 (0   : BitVec 12))          -- 133: a0 = subDescPtr
  , .base (.JAL  .x1  (relJalOff 134 daOffCR))         -- 134: call compRoundTriStrided
  ]

-- Block 6: `formatYukonInputCode` + epilogue (`135..150`, 16 instrs)
def daYukonEpiCode : List Instruction :=
  [ .base (.LD   .x10 .x8  (192 : BitVec 12))          -- 135: yukon_in_ptr
  , .base (.LD   .x11 .x8  (184 : BitVec 12))          -- 136: z_buf
  , .base (.ADDI .x12 .x18 (0   : BitVec 12))          -- 137: k_out
  , .base (.LD   .x13 .x8  (56  : BitVec 12))          -- 138: L_Z
  , .base (.LD   .x14 .x8  (120 : BitVec 12))          -- 139: L_out
  , .base (.JAL  .x1  (relJalOff 140 daOffYukon))      -- 140: call formatYukonInput
  , .base (.ADDI .x10 .x18 (0   : BitVec 12))          -- 141: a0 = k_out
  , .base (.ADDI .x11 .x19 (0   : BitVec 12))          -- 142: a1 = s0_rel
  , .base (.LD   .x1  .x9  (0   : BitVec 12))          -- 143: restore ra
  , .base (.LD   .x8  .x9  (8   : BitVec 12))          -- 144: restore s0
  , .base (.LD   .x18 .x9  (24  : BitVec 12))          -- 145: restore s2
  , .base (.LD   .x19 .x9  (32  : BitVec 12))          -- 146: restore s3
  , .base (.LD   .x20 .x9  (40  : BitVec 12))          -- 147: restore s4
  , .base (.LD   .x21 .x9  (48  : BitVec 12))          -- 148: restore s5
  , .base (.LD   .x22 .x9  (56  : BitVec 12))          -- 149: restore s6
  , .base (.LD   .x9  .x9  (16  : BitVec 12))          -- 150: restore s1 LAST
  ]

def dualACompressCore : List Instruction :=
  daPrologueCode ++ daTrimCode ++ daCapCode ++ daExtScaleCode ++
  daULoCode ++ daCompRoundCode ++ daYukonEpiCode

def dualACompressJalrCode : List Instruction :=
  jalrWrapCode dualACompressCore

/-- Full self-contained, 100%-relocatable Dual Mode A single-call `JALR` compression bundle
(`1,173` instructions = `152` driver + `1,021` sub-kernels). ZERO matrix inversion, ZERO copy RAM on `MU`. -/
def dualACompressBundleCode : List Instruction :=
  dualACompressJalrCode ++ dualSelectSuffixCode ++ biCopyCode ++ dualCapClampCode ++
  dualFindExtremumCode ++ dualScalePrepCode ++ dualPrepULoStridedCode ++
  compRoundTriStridedCode ++ formatYukonInputCode

theorem daPrologueCode_len : daPrologueCode.length = 14 := rfl
theorem daTrimCode_len : daTrimCode.length = 29 := rfl
theorem daCapCode_len : daCapCode.length = 13 := rfl
theorem daExtScaleCode_len : daExtScaleCode.length = 25 := rfl
theorem daULoCode_len : daULoCode.length = 20 := rfl
theorem daCompRoundCode_len : daCompRoundCode.length = 34 := rfl
theorem daYukonEpiCode_len : daYukonEpiCode.length = 16 := rfl

theorem dualACompressCore_length : dualACompressCore.length = 151 := by
  unfold dualACompressCore
  simp only [List.length_append, daPrologueCode_len, daTrimCode_len, daCapCode_len,
    daExtScaleCode_len, daULoCode_len, daCompRoundCode_len, daYukonEpiCode_len]

theorem dualACompressJalrCode_length : dualACompressJalrCode.length = 152 := by
  unfold dualACompressJalrCode
  rw [jalrWrapCode_length, dualACompressCore_length]

theorem dualACompressBundleCode_length : dualACompressBundleCode.length = 1173 := by
  unfold dualACompressBundleCode
  simp only [List.length_append, dualACompressJalrCode_length, dualSelectSuffixCode_length,
    biCopyCode_length, dualCapClampCode_length, dualFindExtremumCode_length,
    dualScalePrepCode_length, dualPrepULoStridedCode_length, compRoundTriStridedCode_length,
    formatYukonInputCode_length]

theorem dualACompressCore_encodable : dualACompressCore.all isEncodable = true := by
  unfold dualACompressCore
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩

theorem dualACompressBundleCode_encodable : dualACompressBundleCode.all isEncodable = true := by
  unfold dualACompressBundleCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨jalrWrapCode_encodable dualACompressCore_encodable, dualSelectSuffixCode_encodable⟩,
    biCopyCode_encodable⟩, dualCapClampCode_encodable⟩, dualFindExtremumCode_encodable⟩,
    dualScalePrepCode_encodable⟩, dualPrepULoStridedCode_encodable⟩,
    compRoundTriStridedCode_encodable⟩, formatYukonInputCode_encodable⟩

theorem dualACompressJalrCode_preservesSp : codePreservesSp dualACompressJalrCode = true :=
  jalrWrapCode_preservesSp (by
    unfold dualACompressCore
    exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
      (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
        (by decide) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))

/-- Exact proven RV64IM cycle bound for `dualACompressJalrCode`. -/
def dualACompressJalrCyc (c : DualACompressCfg) (k_out : Nat) : Nat :=
  14 +
  (33 + (40 + c.k * (716 + 7 * c.L_D))) +
  (14 + (3 + 8 * (k_out * c.L_D)) + (5 + k_out * (17 + 18 * c.L_D))) +
  (25 + findExtremumCyc k_out c.L_D + scaleTotalCyc (c.scaleCfg k_out)) +
  (20 + prepULoStridedCyc k_out c.L_mu_lo) +
  (31 + crsTotalCyc (c.crCfg k_out)) +
  (17 + formatYukonInputCyc k_out c.L_Z c.L_out)

-- =====================================================================
-- Section 3: Persistent Driver Context & Invariant (`DACtx`, `DAInv`)
-- =====================================================================

structure DACtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : DualACompressCfg) (m : DualACompressMem) (s0 : State) : Prop where
  hslice : SliceAt image base dualACompressBundleCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 1173) < 2 ^ 64

theorem DACtx.sl_drv {regions image base c m s0} (ctx : DACtx regions image base c m s0) :
    SliceAt image base dualACompressJalrCode :=
  ctx.hslice.left.left.left.left.left.left.left.left

theorem DACtx.sl_core {regions image base c m s0} (ctx : DACtx regions image base c m s0) :
    SliceAt image base dualACompressCore :=
  jalrWrap_body ctx.sl_drv

theorem DACtx.sl_sub {regions image base c m s0} (ctx : DACtx regions image base c m s0) :
    SliceAt image (base + daOffSel) dualSelectSuffixCode ∧
    SliceAt image (base + daOffCopy) biCopyCode ∧
    SliceAt image (base + daOffCap) dualCapClampCode ∧
    SliceAt image (base + daOffExt) dualFindExtremumCode ∧
    SliceAt image (base + daOffScale) dualScalePrepCode ∧
    SliceAt image (base + daOffPrepLo) dualPrepULoStridedCode ∧
    SliceAt image (base + daOffCR) compRoundTriStridedCode ∧
    SliceAt image (base + daOffYukon) formatYukonInputCode := by
  have h := ctx.hslice
  have h1 : SliceAt image base (dualACompressJalrCode ++ (dualSelectSuffixCode ++ (biCopyCode ++
      (dualCapClampCode ++ (dualFindExtremumCode ++ (dualScalePrepCode ++
      (dualPrepULoStridedCode ++ (compRoundTriStridedCode ++ formatYukonInputCode)))))))) := by
    unfold dualACompressBundleCode at h; simp only [List.append_assoc] at h; exact h
  have r1 := h1.right; rw [dualACompressJalrCode_length] at r1
  have r2 := r1.right; rw [dualSelectSuffixCode_length, Nat.add_assoc] at r2
  have r3 := r2.right; rw [biCopyCode_length, Nat.add_assoc] at r3
  have r4 := r3.right; rw [dualCapClampCode_length, Nat.add_assoc] at r4
  have r5 := r4.right; rw [dualFindExtremumCode_length, Nat.add_assoc] at r5
  have r6 := r5.right; rw [dualScalePrepCode_length, Nat.add_assoc] at r6
  have r7 := r6.right; rw [dualPrepULoStridedCode_length, Nat.add_assoc] at r7
  have r8 := r7.right; rw [compRoundTriStridedCode_length, Nat.add_assoc] at r8
  exact ⟨r1.left, r2.left, r3.left, r4.left, r5.left, r6.left, r7.left, r8⟩

private theorem da_core_blocks {image base} (h : SliceAt image base dualACompressCore) :
    SliceAt image base daPrologueCode ∧
    SliceAt image (base + 14) daTrimCode ∧
    SliceAt image (base + 43) daCapCode ∧
    SliceAt image (base + 56) daExtScaleCode ∧
    SliceAt image (base + 81) daULoCode ∧
    SliceAt image (base + 101) daCompRoundCode ∧
    SliceAt image (base + 135) daYukonEpiCode := by
  have h1 : SliceAt image base (daPrologueCode ++ (daTrimCode ++ (daCapCode ++
      (daExtScaleCode ++ (daULoCode ++ (daCompRoundCode ++ daYukonEpiCode)))))) := by
    unfold dualACompressCore at h; simp only [List.append_assoc] at h; exact h
  have r1 := h1.right; rw [daPrologueCode_len] at r1
  have r2 := r1.right; rw [daTrimCode_len, Nat.add_assoc] at r2
  have r3 := r2.right; rw [daCapCode_len, Nat.add_assoc] at r3
  have r4 := r3.right; rw [daExtScaleCode_len, Nat.add_assoc] at r4
  have r5 := r4.right; rw [daULoCode_len, Nat.add_assoc] at r5
  have r6 := r5.right; rw [daCompRoundCode_len, Nat.add_assoc] at r6
  exact ⟨h1.left, r1.left, r2.left, r3.left, r4.left, r5.left, r6⟩

theorem DACtx.sl_b0 {regions image base c m s0} (ctx : DACtx regions image base c m s0) : SliceAt image base daPrologueCode := (da_core_blocks ctx.sl_core).1
theorem DACtx.sl_b1 {regions image base c m s0} (ctx : DACtx regions image base c m s0) : SliceAt image (base + 14) daTrimCode := (da_core_blocks ctx.sl_core).2.1
theorem DACtx.sl_b2 {regions image base c m s0} (ctx : DACtx regions image base c m s0) : SliceAt image (base + 43) daCapCode := (da_core_blocks ctx.sl_core).2.2.1
theorem DACtx.sl_b3 {regions image base c m s0} (ctx : DACtx regions image base c m s0) : SliceAt image (base + 56) daExtScaleCode := (da_core_blocks ctx.sl_core).2.2.2.1
theorem DACtx.sl_b4 {regions image base c m s0} (ctx : DACtx regions image base c m s0) : SliceAt image (base + 81) daULoCode := (da_core_blocks ctx.sl_core).2.2.2.2.1
theorem DACtx.sl_b5 {regions image base c m s0} (ctx : DACtx regions image base c m s0) : SliceAt image (base + 101) daCompRoundCode := (da_core_blocks ctx.sl_core).2.2.2.2.2.1
theorem DACtx.sl_b6 {regions image base c m s0} (ctx : DACtx regions image base c m s0) : SliceAt image (base + 135) daYukonEpiCode := (da_core_blocks ctx.sl_core).2.2.2.2.2.2

theorem DACtx.work_sub_ok {regions image base c m s0} (ctx : DACtx regions image base c m s0) :
    BufOk regions image m.subDescPtr 15 true ∧
    BufOk regions image m.regSavePtr 8 true ∧
    BufOk regions image m.subScrPtr c.subScratchWords true := by
  have hw := ctx.hm.hwork
  refine ⟨hw.sub (off := 8) (n := 15) (by unfold DualACompressCfg.workWords; omega),
    hw.sub (off := 24) (n := 8) (by unfold DualACompressCfg.workWords; omega),
    hw.sub (off := 32) (n := c.subScratchWords) (by unfold DualACompressCfg.workWords; omega)⟩

/-- Callee-saved registers untouched by the driver (`sp, s7..s11`). -/
def DAHiReg (r : Reg) : Prop :=
  IsFullCalleeSaved r ∧ r ≠ .x1 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22

/-- Persistent driver state invariant across Stages 0–6 of `dualACompressCore`. -/
structure DAInv (c : DualACompressCfg) (m : DualACompressMem) (s0 st : State) : Prop where
  hmod : MemExcept s0 st (m.ModRange c)
  hsv0 : rdW st (m.work_ptr + 0)  = s0.getReg .x1
  hsv1 : rdW st (m.work_ptr + 8)  = s0.getReg .x8
  hsv2 : rdW st (m.work_ptr + 16) = s0.getReg .x9
  hsv3 : rdW st (m.work_ptr + 24) = s0.getReg .x18
  hsv4 : rdW st (m.work_ptr + 32) = s0.getReg .x19
  hsv5 : rdW st (m.work_ptr + 40) = s0.getReg .x20
  hsv6 : rdW st (m.work_ptr + 48) = s0.getReg .x21
  hsv7 : rdW st (m.work_ptr + 56) = s0.getReg .x22
  hhi  : ∀ r, DAHiReg r → st.getReg r = s0.getReg r
  hs0  : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1  : st.getReg .x9  = BitVec.ofNat 64 m.work_ptr
  hs6  : st.getReg .x22 = BitVec.ofNat 64 m.subDescPtr

theorem DAInv.preserve {regions image base c m s0 st st'} {P : Nat → Prop}
    (inv : DAInv c m s0 st) (ctx : DACtx regions image base c m s0)
    (hme : MemExcept st st' P)
    (hP_sub : ∀ a, P a → m.ModRange c a)
    (hP_nosv : ∀ a, InRange a m.work_ptr (m.work_ptr + 64) → ¬P a)
    (hreg : ∀ r, IsFullCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → st'.getReg r = st.getReg r) :
    DAInv c m s0 st' := by
  have hlt := ctx.hm.hwork.lt_pow64
  have hw8 : 8 ≤ c.workWords := by unfold DualACompressCfg.workWords; omega
  have hsv : ∀ j < 8, rdW st' (m.work_ptr + 8 * j) = rdW st (m.work_ptr + 8 * j) := fun j hj =>
    hme.rdW_eq (by omega) (hP_nosv _ ⟨by omega, by omega⟩)
  exact ⟨inv.hmod.trans (hme.mono hP_sub),
    (hsv 0 (by decide)).trans inv.hsv0, (hsv 1 (by decide)).trans inv.hsv1,
    (hsv 2 (by decide)).trans inv.hsv2, (hsv 3 (by decide)).trans inv.hsv3,
    (hsv 4 (by decide)).trans inv.hsv4, (hsv 5 (by decide)).trans inv.hsv5,
    (hsv 6 (by decide)).trans inv.hsv6, (hsv 7 (by decide)).trans inv.hsv7,
    fun r hr => (hreg r hr.1 hr.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1).trans (inv.hhi r hr),
    (hreg .x8 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs0,
    (hreg .x9 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs1,
    (hreg .x22 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs6⟩

theorem DAInv.desc_rdW {regions image base c m s0 st} (inv : DAInv c m s0 st)
    (ctx : DACtx regions image base c m s0) {idx : Nat} (hidx : idx < 27) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (ctx.hm.hro_desc _ ⟨by omega, by omega⟩)

theorem DAInv.d_rdW {regions image base c m s0 st} (inv : DAInv c m s0 st)
    (ctx : DACtx regions image base c m s0) {idx : Nat} (hidx : idx < c.n * c.L_D) :
    rdW st (m.D_base + 8 * idx) = rdW s0 (m.D_base + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hD.lt_pow64; omega) (ctx.hm.hro_D _ ⟨by omega, by omega⟩)

theorem DAInv.mu_rdW {regions image base c m s0 st} (inv : DAInv c m s0 st)
    (ctx : DACtx regions image base c m s0) {idx : Nat} (hidx : idx < c.n * c.n * c.L_mu_hi) :
    rdW st (m.MU_base + 8 * idx) = rdW s0 (m.MU_base + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hMU.lt_pow64; omega) (ctx.hm.hro_MU _ ⟨by omega, by omega⟩)

theorem DAInv.tau_rdW {regions image base c m s0 st} (inv : DAInv c m s0 st)
    (ctx : DACtx regions image base c m s0) (hc1 : c.enable_cap = 1) {idx : Nat} (hidx : idx < c.L_D) :
    rdW st (m.tau_sq_ptr + 8 * idx) = rdW s0 (m.tau_sq_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := (ctx.hm.htau hc1).lt_pow64; omega) (ctx.hm.hro_tau hc1 _ ⟨by omega, by omega⟩)

theorem DAInv.H_rdW {regions image base c m s0 st} (inv : DAInv c m s0 st)
    (ctx : DACtx regions image base c m s0) {idx : Nat} (hidx : idx < c.L_Z) :
    rdW st (m.H_ptr + 8 * idx) = rdW s0 (m.H_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hH.lt_pow64; omega) (ctx.hm.hro_H _ ⟨by omega, by omega⟩)

/-- Helper: execute `LD x5, x8, 8*srcIdx; SD x22, x5, 8*dstIdx` copying a field from `desc_ptr`
into `subDescPtr[dstIdx]`, preserving `DAInv` and all registers other than `x5`. -/
theorem da_copy_desc_to_sub {regions : MemoryRegions} {image : Image} {base bOff off srcIdx dstIdx : Nat}
    {c : DualACompressCfg} {m : DualACompressMem} {s0 st : State} {blk : List Instruction}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 st)
    (hsl : SliceAt image (base + bOff) blk)
    (hld : fetch image st = some (.base (.LD .x5 .x8 (BitVec.ofNat 12 (8 * srcIdx)))))
    (hsd : ∀ u, u.pc = pcAt (base + bOff + off + 1) →
      fetch image u = some (.base (.SD .x22 .x5 (BitVec.ofNat 12 (8 * dstIdx)))))
    (hpc : st.pc = pcAt (base + bOff + off))
    (hsrc : srcIdx < 27) (hdst : dstIdx < 15) :
    ∃ u : State, GuardedRuns regions image st u 2 2 ∧
      u.pc = pcAt (base + bOff + (off + 2)) ∧
      rdW u (m.subDescPtr + 8 * dstIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      u.getReg .x5 = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.subDescPtr + 8 * dstIdx → rdW u a = rdW st a) ∧
      (∀ r, r ≠ .x5 → u.getReg r = st.getReg r) ∧
      DAInv c m s0 u := by
  have _ := hsl
  have hsd_buf := ctx.work_sub_ok.1
  have hdeq : rdW st (m.desc_ptr + 8 * srcIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) := inv.desc_rdW ctx hsrc
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word hld hpc ctx.hm.hdesc hsrc (by omega) inv.hs0 (by decide)
  obtain ⟨u, ru, hpu, hwr, hfr, hru⟩ := step_sd_word (hsd t1 hp1) hp1 hsd_buf hdst (by omega) ((hr1 .x22 (by decide)).trans inv.hs6)
  have hme : MemExcept st u (fun a => a = m.subDescPtr + 8 * dstIdx) := fun a ha hne =>
    (hfr a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1])
  have hinv_u : DAInv c m s0 u := inv.preserve ctx hme
    (fun a ha => by subst ha; right; right; right; right; right; right; unfold DualACompressMem.subDescPtr DualACompressCfg.workWords; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by unfold DualACompressMem.subDescPtr at heq; omega)
    (fun r hr _ _ _ _ _ => (hru r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))
  exact ⟨u, rt1.thenDo ru, by simpa only [Nat.add_assoc] using hpu,
    hwr.trans (hx5_1.trans hdeq), (hru .x5).trans (hx5_1.trans hdeq),
    fun a ha hne => (hfr a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1]),
    fun r h5 => (hru r).trans (hr1 r h5), hinv_u⟩

/-- Helper: execute `SD x22, reg, 8*dstIdx` writing a register into `subDescPtr[dstIdx]`,
preserving `DAInv` and all registers! -/
theorem da_sd_sub {regions : MemoryRegions} {image : Image} {base bOff off dstIdx : Nat}
    {c : DualACompressCfg} {m : DualACompressMem} {s0 st : State} {reg : Reg}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 st)
    (hsd : fetch image st = some (.base (.SD .x22 reg (BitVec.ofNat 12 (8 * dstIdx)))))
    (hpc : st.pc = pcAt (base + bOff + off)) (hdst : dstIdx < 15) :
    ∃ u : State, GuardedRuns regions image st u 1 1 ∧
      u.pc = pcAt (base + bOff + (off + 1)) ∧
      rdW u (m.subDescPtr + 8 * dstIdx) = st.getReg reg ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.subDescPtr + 8 * dstIdx → rdW u a = rdW st a) ∧
      (∀ r, u.getReg r = st.getReg r) ∧
      DAInv c m s0 u := by
  obtain ⟨u, ru, hpu, hwr, hfr, hru⟩ := step_sd_word hsd hpc ctx.work_sub_ok.1 hdst (by omega) inv.hs6
  have hinv_u := inv.preserve ctx (fun a ha hne => hfr a ha hne)
    (fun a ha => by subst ha; right; right; right; right; right; right; unfold DualACompressMem.subDescPtr DualACompressCfg.workWords; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by unfold DualACompressMem.subDescPtr at heq; omega)
    (fun r _ _ _ _ _ _ => hru r)
  exact ⟨u, ru, by simpa only [Nat.add_assoc] using hpu, hwr, hfr, hru, hinv_u⟩

-- =====================================================================
-- Section 4: Stages 0–3 (`Prologue`, `Trim`, `Cap`, `Extremum + Scale`)
-- =====================================================================

private theorem da_prologue_save {regions image base c m s0}
    (ctx : DACtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ t9 : State, GuardedRuns regions image s0 t9 9 9 ∧
      t9.pc = pcAt (base + 9) ∧ MemExcept s0 t9 (m.ModRange c) ∧
      t9.getReg .x5 = BitVec.ofNat 64 m.work_ptr ∧
      (∀ r, r ≠ .x5 → t9.getReg r = s0.getReg r) ∧
      rdW t9 (m.work_ptr + 0)  = s0.getReg .x1  ∧ rdW t9 (m.work_ptr + 8)  = s0.getReg .x8  ∧
      rdW t9 (m.work_ptr + 16) = s0.getReg .x9  ∧ rdW t9 (m.work_ptr + 24) = s0.getReg .x18 ∧
      rdW t9 (m.work_ptr + 32) = s0.getReg .x19 ∧ rdW t9 (m.work_ptr + 40) = s0.getReg .x20 ∧
      rdW t9 (m.work_ptr + 48) = s0.getReg .x21 ∧ rdW t9 (m.work_ptr + 56) = s0.getReg .x22 := by
  have hsl := ctx.sl_b0; have hw_lt : 8 ≤ c.workWords := by unfold DualACompressCfg.workWords; omega
  have hpc0 : s0.pc = pcAt (base + 0) := by rwa [Nat.add_zero]
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 26) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) hx10 (by decide)
  rw [ctx.hdesc.hwork_ptr] at hx5_1
  obtain ⟨t2, r2, hp2, hw0, hf0, hr2⟩ := step_sd_word (i := 0) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 ctx.hm.hwork (by omega) (by decide) hx5_1
  obtain ⟨t3, r3, hp3, hw1, hf1, hr3⟩ := step_sd_word (i := 1) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hwork (by omega) (by decide) ((hr2 .x5).trans hx5_1)
  obtain ⟨t4, r4, hp4, hw2, hf2, hr4⟩ := step_sd_word (i := 2) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 ctx.hm.hwork (by omega) (by decide) ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))
  obtain ⟨t5, r5, hp5, hw3, hf3, hr5⟩ := step_sd_word (i := 3) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 ctx.hm.hwork (by omega) (by decide) ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1)))
  obtain ⟨t6, r6, hp6, hw4, hf4, hr6⟩ := step_sd_word (i := 4) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 ctx.hm.hwork (by omega) (by decide) ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))))
  obtain ⟨t7, r7, hp7, hw5, hf5, hr7⟩ := step_sd_word (i := 5) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 ctx.hm.hwork (by omega) (by decide) ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1)))))
  obtain ⟨t8, r8, hp8, hw6, hf6, hr8⟩ := step_sd_word (i := 6) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 ctx.hm.hwork (by omega) (by decide) ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))))))
  obtain ⟨t9, r9, hp9, hw7, hf7, hr9⟩ := step_sd_word (i := 7) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 ctx.hm.hwork (by omega) (by decide) ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1)))))))
  have hlt64 := ctx.hm.hwork.lt_pow64
  have hr9_s0 : ∀ r, r ≠ .x5 → t9.getReg r = s0.getReg r := fun r h5 =>
    (hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r h5))))))))
  have hmem9 : MemExcept s0 t9 (m.ModRange c) := fun a ha hnot => by
    have hnw : ∀ j < 8, a ≠ m.work_ptr + 8 * j := fun j hj heq => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
    rw [hf7 a ha (hnw 7 (by decide)), hf6 a ha (hnw 6 (by decide)), hf5 a ha (hnw 5 (by decide)),
        hf4 a ha (hnw 4 (by decide)), hf3 a ha (hnw 3 (by decide)), hf2 a ha (hnw 2 (by decide)),
        hf1 a ha (hnw 1 (by decide)), hf0 a ha (hnw 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hm1]
  have r1_9 := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  refine ⟨t9, r1_9, by simpa only [Nat.add_assoc] using hp9, hmem9,
    (hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))))))),
    hr9_s0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), show m.work_ptr + 0 = m.work_ptr + 8 * 0 by omega, hw0, hr1 .x1 (by decide)]
  · rw [hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.work_ptr + 8 = m.work_ptr + 8 * 1 by omega, hw1, hr2 .x8, hr1 .x8 (by decide)]
  · rw [hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.work_ptr + 16 = m.work_ptr + 8 * 2 by omega, hw2, hr3 .x9, hr2 .x9, hr1 .x9 (by decide)]
  · rw [hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.work_ptr + 24 = m.work_ptr + 8 * 3 by omega, hw3, hr4 .x18, hr3 .x18, hr2 .x18, hr1 .x18 (by decide)]
  · rw [hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show m.work_ptr + 32 = m.work_ptr + 8 * 4 by omega, hw4, hr5 .x19, hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19 (by decide)]
  · rw [hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show m.work_ptr + 40 = m.work_ptr + 8 * 5 by omega, hw5, hr6 .x20, hr5 .x20, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20 (by decide)]
  · rw [hf7 _ (by omega) (by omega), show m.work_ptr + 48 = m.work_ptr + 8 * 6 by omega, hw6, hr7 .x21, hr6 .x21, hr5 .x21, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21 (by decide)]
  · rw [show m.work_ptr + 56 = m.work_ptr + 8 * 7 by omega, hw7, hr8 .x22, hr7 .x22, hr6 .x22, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22 (by decide)]

theorem da_prologue_spec {regions image base c m s0}
    (ctx : DACtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 14 14 ∧
      s1.pc = pcAt (base + 14) ∧ DAInv c m s0 s1 ∧
      s1.getReg .x18 = BitVec.ofNat 64 c.k ∧
      s1.getReg .x19 = BitVec.ofNat 64 0 := by
  have hsl := ctx.sl_b0
  obtain ⟨t9, r1_9, hp9, hmem9, hx5_9, hr9_s0, hsv9⟩ := da_prologue_save ctx hpc hx10
  obtain ⟨t10, r10, hp10, hm10, hx8_10, hr10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 (by decide)
  obtain ⟨t11, r11, hp11, hm11, hx9_11, hr11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp10) hp10 (by decide)
  have hx8_11 : t11.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr11 .x8 (by decide)).trans (hx8_10.trans ((hr9_s0 .x10 (by decide)).trans hx10))
  obtain ⟨t12, r12, hp12, hm12, hx18_12, hr12⟩ := step_ld_word (i := 2) (fetch_of_slice hsl (k := 11) (by decide) hp11) hp11 ctx.hm.hdesc (by decide) (by decide) hx8_11 (by decide)
  obtain ⟨t13, r13, hp13, hm13, hx19_13, hr13⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp12) hp12 (by decide)
  rw [sext12_zero] at hx19_13
  obtain ⟨t14, r14, hp14, hm14, hx22_14, hr14⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp13) hp13 (by decide)
  have hm_14_9 : t14.mem = t9.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10)))
  have hkeep_14 : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x22 → t14.getReg r = t9.getReg r := fun r h8 h9 h18 h19 h22 =>
    (hr14 r h22).trans ((hr13 r h19).trans ((hr12 r h18).trans ((hr11 r h9).trans (hr10 r h8))))
  have hx9_14 : t14.getReg .x9 = BitVec.ofNat 64 m.work_ptr :=
    (hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans (hx9_11.trans ((hr10 .x5 (by decide)).trans hx5_9))))
  have hx22_14' : t14.getReg .x22 = BitVec.ofNat 64 m.subDescPtr := by
    rw [hx22_14, hr13 .x9 (by decide), hr12 .x9 (by decide), hx9_11, hr10 .x5 (by decide), hx5_9, da_sext12_64, bv64_add]
  have hdesc2 : rdW t11 (m.desc_ptr + 8 * 2) = BitVec.ofNat 64 c.k := by
    rw [show rdW t11 _ = rdW t9 _ by unfold rdW MachineState.getMem; rw [hm11, hm10],
        hmem9.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (ctx.hm.hro_desc _ ⟨by omega, by omega⟩)]
    exact ctx.hdesc.hk
  have hrun := ((((r1_9.thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14
  refine ⟨t14, GuardedRunsLe.of_exact hrun, by simpa only [Nat.add_assoc] using hp14,
    ⟨hmem9.trans (MemExcept.of_mem_eq hm_14_9 _),
      (by unfold rdW MachineState.getMem; rw [hm_14_9] : rdW t14 _ = rdW t9 _).trans hsv9.1,
      (by unfold rdW MachineState.getMem; rw [hm_14_9] : rdW t14 _ = rdW t9 _).trans hsv9.2.1,
      (by unfold rdW MachineState.getMem; rw [hm_14_9] : rdW t14 _ = rdW t9 _).trans hsv9.2.2.1,
      (by unfold rdW MachineState.getMem; rw [hm_14_9] : rdW t14 _ = rdW t9 _).trans hsv9.2.2.2.1,
      (by unfold rdW MachineState.getMem; rw [hm_14_9] : rdW t14 _ = rdW t9 _).trans hsv9.2.2.2.2.1,
      (by unfold rdW MachineState.getMem; rw [hm_14_9] : rdW t14 _ = rdW t9 _).trans hsv9.2.2.2.2.2.1,
      (by unfold rdW MachineState.getMem; rw [hm_14_9] : rdW t14 _ = rdW t9 _).trans hsv9.2.2.2.2.2.2.1,
      (by unfold rdW MachineState.getMem; rw [hm_14_9] : rdW t14 _ = rdW t9 _).trans hsv9.2.2.2.2.2.2.2,
      fun r hr => (hkeep_14 r hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2).trans (hr9_s0 r (fullCalleeSaved_ne_temp hr.1).1),
      (hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans hx8_11)),
      hx9_14, hx22_14'⟩,
    (hr14 .x18 (by decide)).trans ((hr13 .x18 (by decide)).trans (hx18_12.trans hdesc2)),
    (hr14 .x19 (by decide)).trans hx19_13⟩

private theorem da_stage1_ptrs {regions image base c m s0 st s0_rel k_out}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 st)
    (hs0_lt : s0_rel < c.k) (_hk_eq : k_out = c.k - s0_rel)
    (hpc : st.pc = pcAt (base + 28))
    (hs2 : st.getReg .x18 = BitVec.ofNat 64 k_out)
    (hs3 : st.getReg .x19 = BitVec.ofNat 64 s0_rel) :
    let a_act := c.a + s0_rel
    ∃ s2 : State, GuardedRuns regions image st s2 15 18 ∧
      s2.pc = pcAt (base + 43) ∧ s2.mem = st.mem ∧ DAInv c m s0 s2 ∧
      s2.getReg .x18 = BitVec.ofNat 64 k_out ∧
      s2.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      s2.getReg .x20 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D a_act) ∧
      s2.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n a_act) := by
  dsimp only; have hsl := ctx.sl_b1
  have hpc0 : st.pc = pcAt (base + 14 + 14) := by simpa only [Nat.add_assoc] using hpc
  have ha_lt : c.a + s0_rel < c.n := by have := ctx.hc.hak_le_n; omega
  have haD_lt : (c.a + s0_rel) * c.L_D < 2 ^ 61 := by
    have h1 := Nat.mul_le_mul (show c.a + s0_rel ≤ 2 ^ 15 by have := ctx.hc.hn_bound; omega) (show c.L_D ≤ 2 ^ 12 by have := ctx.hc.hLD_bound; omega); omega
  have haMU_lt : ((c.a + s0_rel) * c.n + (c.a + s0_rel)) * c.L_mu_hi < 2 ^ 61 := by
    have h1 : (c.a + s0_rel) * c.n + (c.a + s0_rel) ≤ 2 ^ 15 * 2 ^ 15 + 2 ^ 15 := by
      have := Nat.mul_le_mul (show c.a + s0_rel ≤ 2 ^ 15 by have := ctx.hc.hn_bound; omega) ctx.hc.hn_bound; have := ctx.hc.hn_bound; omega
    have h2 : ((c.a + s0_rel) * c.n + (c.a + s0_rel)) * c.L_mu_hi ≤ (2 ^ 15 * 2 ^ 15 + 2 ^ 15) * 2 ^ 19 :=
      Nat.mul_le_mul h1 (by have := ctx.hc.hL_sum; omega)
    omega
  obtain ⟨q1, rq1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 14) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  obtain ⟨q2, rq2, hp2, hm2, hx5_2, hr2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hp1) hp1 (by decide)
  have hx8_2 : q2.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)
  obtain ⟨q3, rq3, hp3, hm3, hx6_3, hr3⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 16) (by decide) hp2) hp2 ctx.hm.hdesc (by decide) (by decide) hx8_2 (by decide)
  obtain ⟨q4, rq4, hp4, hm4, hx6_4, hr4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hp3) hp3 (by decide)
  obtain ⟨q5, rq5, hp5, hm5, hx6_5, hr5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp4) hp4 (by decide)
  have hx8_5 : q5.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans hx8_2))
  obtain ⟨q6, rq6, hp6, hm6, hx7_6, hr6⟩ := step_ld_word (i := 16) (fetch_of_slice hsl (k := 19) (by decide) hp5) hp5 ctx.hm.hdesc (by decide) (by decide) hx8_5 (by decide)
  obtain ⟨q7, rq7, hp7, hm7, hx20_7, hr7⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp6) hp6 (by decide)
  have hx8_7 : q7.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans hx8_5)
  obtain ⟨q8, rq8, hp8, hm8, hx6_8, hr8⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 21) (by decide) hp7) hp7 ctx.hm.hdesc (by decide) (by decide) hx8_7 (by decide)
  obtain ⟨q9, rq9, hp9, hm9, hx6_9, hr9⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hp8) hp8 (by decide)
  obtain ⟨q10, rq10, hp10, hm10, hx6_10, hr10⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hp9) hp9 (by decide)
  have hx8_10 : q10.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans hx8_7))
  obtain ⟨q11, rq11, hp11, hm11, hx7_11, hr11⟩ := step_ld_word (i := 10) (fetch_of_slice hsl (k := 24) (by decide) hp10) hp10 ctx.hm.hdesc (by decide) (by decide) hx8_10 (by decide)
  obtain ⟨q12, rq12, hp12, hm12, hx6_12, hr12⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp11) hp11 (by decide)
  obtain ⟨q13, rq13, hp13, hm13, hx6_13, hr13⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hp12) hp12 (by decide)
  have hx8_13 : q13.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans hx8_10))
  obtain ⟨q14, rq14, hp14, hm14, hx7_14, hr14⟩ := step_ld_word (i := 17) (fetch_of_slice hsl (k := 27) (by decide) hp13) hp13 ctx.hm.hdesc (by decide) (by decide) hx8_13 (by decide)
  obtain ⟨q15, rq15, hp15, hm15, hx21_15, hr15⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hp14) hp14 (by decide)
  have hm15_st : q15.mem = st.mem := hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))))
  have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x21 → q15.getReg r = st.getReg r := fun r h5 h6 h7 h20 h21 =>
    (hr15 r h21).trans ((hr14 r h7).trans ((hr13 r h6).trans ((hr12 r h6).trans ((hr11 r h7).trans ((hr10 r h6).trans ((hr9 r h6).trans ((hr8 r h6).trans ((hr7 r h20).trans ((hr6 r h7).trans ((hr5 r h6).trans ((hr4 r h6).trans ((hr3 r h6).trans ((hr2 r h5).trans (hr1 r h5))))))))))))))
  have hx5_a : q2.getReg .x5 = BitVec.ofNat 64 (c.a + s0_rel) := by
    rw [hx5_2, hx5_1, inv.desc_rdW ctx (by decide), ctx.hdesc.ha, hr1 .x19 (by decide), hs3, bv64_add]
  have hx20_7' : q7.getReg .x20 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D (c.a + s0_rel)) := by
    rw [hx20_7, hx7_6, show rdW q5 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hD_base, hr6 .x6 (by decide), hx6_5, hx6_4,
        hr3 .x5 (by decide), hx5_a, hx6_3, show rdW q2 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hLD, pm_mul_bv, pm_slli3 haD_lt, bv64_add]
  have hx21_15' : q15.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel)) := by
    have hx5_8 : q8.getReg .x5 = BitVec.ofNat 64 (c.a + s0_rel) :=
      (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_a)))))
    rw [hx21_15, hx7_14, show rdW q13 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hMU_base, hr14 .x6 (by decide), hx6_13, hx6_12,
        hr11 .x6 (by decide), hx6_10, hx6_9, hx5_8, hx6_8,
        show rdW q7 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hn, hr9 .x5 (by decide), hx5_8, hx7_11,
        show rdW q10 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hLhi, pm_mul_bv, bv64_add, pm_mul_bv, pm_slli3 haMU_lt, bv64_add]
  have r1_8 := ((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8
  have r9_15 := (((((rq9.thenDo rq10).thenDo rq11).thenDo rq12).thenDo rq13).thenDo rq14).thenDo rq15
  have hinv_s2 := inv.preserve ctx (MemExcept.of_mem_eq hm15_st (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr _ _ _ h20 h21 => hkeep r (fullCalleeSaved_ne_temp hr).1 (fullCalleeSaved_ne_temp hr).2.1 (fullCalleeSaved_ne_temp hr).2.2.1 h20 h21)
  exact ⟨q15, r1_8.thenDo r9_15, by simpa only [Nat.add_assoc] using hp15, hm15_st, hinv_s2,
    (hkeep .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2,
    (hkeep .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3,
    (hr15 .x20 (by decide)).trans ((hr14 .x20 (by decide)).trans ((hr13 .x20 (by decide)).trans ((hr12 .x20 (by decide)).trans ((hr11 .x20 (by decide)).trans ((hr10 .x20 (by decide)).trans ((hr9 .x20 (by decide)).trans ((hr8 .x20 (by decide)).trans hx20_7'))))))),
    hx21_15'⟩

theorem da_stage1_trim_spec {regions image base c m s0 s1}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 s1)
    (hpc : s1.pc = pcAt (base + 14))
    (hs2 : s1.getReg .x18 = BitVec.ofNat 64 c.k)
    (hs3 : s1.getReg .x19 = BitVec.ofNat 64 0)
    (hDpos : c.enable_trim = 1 → ∀ i < c.k, 0 < getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D) :
    let logs : Nat → Nat := fun i => if i < c.k then intLog2BinSqSpec (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D) else 0
    ∃ (s2 : State) (s0_rel : Nat),
      let k_out := c.k - s0_rel
      let a_act := c.a + s0_rel
      GuardedRunsLe regions image s1 s2 (33 + (40 + c.k * (716 + 7 * c.L_D))) (33 + (40 + c.k * (716 + 7 * c.L_D))) ∧
      s2.pc = pcAt (base + 43) ∧ DAInv c m s0 s2 ∧
      s0_rel < c.k ∧ (c.enable_trim = 0 → s0_rel = 0) ∧
      s2.getReg .x18 = BitVec.ofNat 64 k_out ∧
      s2.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      s2.getReg .x20 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D a_act) ∧
      s2.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n a_act) ∧
      (c.enable_trim = 1 → ∀ u ∈ Finset.range c.k,
        suffixScale (logQuantDiag (t := c.k) logs) u ≤ suffixScale (logQuantDiag (t := c.k) logs) s0_rel) := by
  dsimp only; have hsl := ctx.sl_b1
  have hpc0 : s1.pc = pcAt (base + 14 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 3) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  have hx5_v : t1.getReg .x5 = BitVec.ofNat 64 c.enable_trim := by rw [hx5_1, inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.htrim
  rcases ctx.hc.htrim_flag with h0 | h1
  · obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, h0, getReg_x0]) (pm_pcAt_br base (by omega) (by decide) (by decide))
    have hinv2 := inv.preserve ctx (MemExcept.of_mem_eq (hm2.trans hm1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => (hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))
    obtain ⟨s2, rpt, hps2, _, hinv_s2, hs2', hs3', hs4', hs5'⟩ :=
      da_stage1_ptrs ctx hinv2 ctx.hc.hk_pos (Nat.sub_zero c.k).symm hp2
        ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2)) ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hs3))
    exact ⟨s2, 0, (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rpt)).mono (by omega) (by omega),
      hps2, hinv_s2, ctx.hc.hk_pos, fun _ => rfl, hs2', hs3', hs4', hs5', fun h1' => absurd (h0.symm.trans h1') (by decide)⟩
  · obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, h1, getReg_x0]; decide)
    have hx8_2 : t2.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr2 .x8).trans ((hr1 .x8 (by decide)).trans inv.hs0)
    obtain ⟨t3, rt3, hp3, hm3, hx5_3, hr3⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hdesc (by decide) (by decide) hx8_2 (by decide)
    obtain ⟨t4, rt4, hp4, hm4, hx11_4, hr4⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 ctx.hm.hdesc (by decide) (by decide) ((hr3 .x8 (by decide)).trans hx8_2) (by decide)
    obtain ⟨t5, rt5, hp5, hm5, hx5_5, hr5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (by decide)
    obtain ⟨t6, rt6, hp6, hm6, hx5_6, hr6⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (by decide)
    have hx8_6 : t6.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans hx8_2)))
    obtain ⟨t7, rt7, hp7, hm7, hx6_7, hr7⟩ := step_ld_word (i := 16) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 ctx.hm.hdesc (by decide) (by decide) hx8_6 (by decide)
    obtain ⟨t8, rt8, hp8, hm8, hx10_8, hr8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 (by decide)
    obtain ⟨t9, rt9, hp9, hm9, hx12_9, hr9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 (by decide)
    have hx8_9 : t9.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6))
    obtain ⟨t10, rt10, hp10, hm10, hx13_10, hr10⟩ := step_ld_word (i := 25) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 ctx.hm.hdesc (by decide) (by decide) hx8_9 (by decide)
    obtain ⟨t11, rt11, hp11, hm11, hx14_11, hr11⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp10) hp10 (by decide)
    obtain ⟨t12, rt12, hp12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp11) hp11 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    have hm12_1 : t12.mem = s1.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
    have haD_lt : c.a * c.L_D < 2 ^ 61 := by
      have := Nat.mul_le_mul (show c.a ≤ 2 ^ 15 by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega) (show c.L_D ≤ 2 ^ 12 by have := ctx.hc.hLD_bound; omega); omega
    have hD_t12 : ∀ i < c.k, getU t12 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D = getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D := fun i hi =>
      getU_congr fun w hw => by
        rw [show rdW t12 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm12_1],
            show dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i + 8 * w = m.D_base + 8 * ((c.a + i) * c.L_D + w) by unfold dSubPtr; ring]
        have hlt : (c.a + i) * c.L_D + w < c.n * c.L_D := by
          have := Nat.mul_le_mul_right c.L_D (show c.a + i + 1 ≤ c.n by have := ctx.hc.hak_le_n; omega); rw [Nat.succ_mul] at this; omega
        exact inv.d_rdW ctx hlt
    have hsl_sel := ctx.sl_sub.1
    have hD_sub : BufOk regions (maskImage image (base + daOffSel) dualSelectSuffixCode.length) (dSubPtr m.D_base c.L_D c.a) (c.k * c.L_D) false := dSub_buf ctx.hm.hD ctx.hc.hak_le_n
    have hlog_m : BufOk regions (maskImage image (base + daOffSel) dualSelectSuffixCode.length) m.log_buf c.k true := ctx.hm.hlog h1
    have hsv_m : BufOk regions (maskImage image (base + daOffSel) dualSelectSuffixCode.length) m.regSavePtr 8 true := ctx.work_sub_ok.2.1
    have hkd_pos : 0 < c.k * c.L_D := Nat.mul_pos ctx.hc.hk_pos ctx.hc.hLD_pos
    have hkd_le : (c.a + c.k) * c.L_D ≤ c.n * c.L_D := Nat.mul_le_mul_right c.L_D ctx.hc.hak_le_n
    have hdisj_DL : dSubPtr m.D_base c.L_D c.a + 8 * (c.k * c.L_D) ≤ m.log_buf ∨ m.log_buf + 8 * c.k ≤ dSubPtr m.D_base c.L_D c.a := by
      by_contra h; push Not at h; unfold dSubPtr at h
      have h1' : InRange (max m.log_buf (dSubPtr m.D_base c.L_D c.a)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by
        unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_le; omega
      exact ctx.hm.hro_D _ h1' (Or.inl ⟨h1, by have := ctx.hc.hk_pos; unfold dSubPtr at *; omega, by have := ctx.hc.hk_pos; unfold dSubPtr at *; omega⟩)
    have hdisj_DS : dSubPtr m.D_base c.L_D c.a + 8 * (c.k * c.L_D) ≤ m.regSavePtr ∨ m.regSavePtr + 64 ≤ dSubPtr m.D_base c.L_D c.a := by
      by_contra h; push Not at h; unfold dSubPtr at h
      have h1' : InRange (max m.regSavePtr (dSubPtr m.D_base c.L_D c.a)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by
        unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_le; omega
      exact ctx.hm.hro_D _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualACompressMem.regSavePtr at h ⊢; unfold dSubPtr; omega, by unfold DualACompressMem.regSavePtr at h ⊢; unfold dSubPtr DualACompressCfg.workWords; omega⟩))))))
    have hdisj_LS : m.log_buf + 8 * c.k ≤ m.regSavePtr ∨ m.regSavePtr + 64 ≤ m.log_buf := by
      rcases ctx.hm.hdisj_log_w h1 with h | h <;> [left; right] <;> unfold DualACompressMem.regSavePtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> omega
    have hinv12 := inv.preserve ctx (MemExcept.of_mem_eq hm12_1 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr h1' _ _ _ _ => (hr12 r h1').trans ((hr11 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.2).trans ((hr10 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.1).trans ((hr9 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hr8 r (fullCalleeSaved_ne_temp hr).2.2.2.1).trans ((hr7 r (fullCalleeSaved_ne_temp hr).2.1).trans ((hr6 r (fullCalleeSaved_ne_temp hr).1).trans ((hr5 r (fullCalleeSaved_ne_temp hr).1).trans ((hr4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans ((hr3 r (fullCalleeSaved_ne_temp hr).1).trans ((hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))))))))))))
    obtain ⟨u1, s0_rel, ru1_m, hpu1, hmem_u1, hcs_u1, hs0_lt, hx10_u1, hx11_u1, hmax_u1, _⟩ :=
      dualSelectSuffix_spec (ret := base + 26) (sliceAt_maskImage hsl_sel) hD_sub hlog_m hsv_m hdisj_DL hdisj_DS hdisj_LS
        ctx.hc.hk_pos (by have := ctx.hc.hLD_bound; omega) (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega)
        (ctx.hc.htrim_prod h1) (fun i hi => by rw [hD_t12 i hi]; exact hDpos h1 i hi)
        (da_base_lt ctx.hbase (by decide)) (da_base_add_lt ctx.hbase (by unfold daOffSel; decide)) hp12 (by rw [hx1_12])
        (by rw [hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide), hr9 .x10 (by decide),
            hx10_8, hx6_7,
            show rdW t6 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1],
            inv.desc_rdW ctx (by decide), ctx.hdesc.hD_base,
            hr7 .x5 (by decide), hx5_6, hx5_5, hr4 .x5 (by decide), hx5_3,
            show rdW t2 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm2, hm1],
            inv.desc_rdW ctx (by decide), ctx.hdesc.ha,
            hx11_4,
            show rdW t3 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1],
            inv.desc_rdW ctx (by decide), ctx.hdesc.hLD,
            pm_mul_bv, pm_slli3 haD_lt, bv64_add])
        ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans (hx11_4.trans ((by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1] : rdW t3 _ = rdW s1 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLD)))))))))))
        ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans (hx12_9.trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2))))))))))))
        ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans (hx13_10.trans ((by unfold rdW MachineState.getMem; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t9 _ = rdW s1 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hlog_buf)))))
        (by rw [hr12 .x14 (by decide), hx14_11, hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9, hr1 .x9 (by decide), inv.hs1, da_sext12_192, bv64_add])
    obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_sel dualSelectSuffixCode_preservesSp ru1_m hcs_u1
    have hme_u1 : MemExcept t12 u1 (fun a => InRange a m.log_buf (m.log_buf + 8 * c.k) ∨ InRange a m.regSavePtr (m.regSavePtr + 64)) :=
      fun a ha hnot => hmem_u1 a ha (by by_contra h; push Not at h; exact hnot (Or.inl h)) (by by_contra h; push Not at h; exact hnot (Or.inr h))
    have hinv_u1 := hinv12.preserve ctx hme_u1
      (fun a ha => by
        rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨h1, h1', h2'⟩
        · right; right; right; right; right; right; unfold DualACompressMem.regSavePtr DualACompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
      (fun a ⟨h1', h2'⟩ ha => by
        rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rcases ctx.hm.hdisj_log_w h1 with hd | hd <;> (try unfold DualACompressCfg.workWords at hd) <;> omega
        · unfold DualACompressMem.regSavePtr at h3; omega)
      (fun r hr _ _ _ _ _ => hfull_u1 r hr)
    have hpu1' : u1.pc = pcAt (base + 14 + 12) := by simpa only [Nat.add_assoc] using hpu1
    obtain ⟨v1, rv1, hpv1, hmv1, hx19_v1, hrv1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpu1') hpu1' (by decide)
    obtain ⟨v2, rv2, hpv2, hmv2, hx18_v2, hrv2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hpv1) hpv1 (by decide)
    have hinv_v2 := hinv_u1.preserve ctx (MemExcept.of_mem_eq (hmv2.trans hmv1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r _ _ h18 h19 _ _ => (hrv2 r h18).trans (hrv1 r h19))
    obtain ⟨s2, rpt, hps2, _, hinv_s2, hs2', hs3', hs4', hs5'⟩ :=
      da_stage1_ptrs ctx hinv_v2 hs0_lt rfl (by simpa only [Nat.add_assoc] using hpv2)
        (hx18_v2.trans ((hrv1 .x11 (by decide)).trans hx11_u1)) ((hrv2 .x19 (by decide)).trans (hx19_v1.trans hx10_u1))
    have hlog_eq : (fun i => if i < c.k then intLog2BinSqSpec (getU t12 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D) else 0) =
        (fun i => if i < c.k then intLog2BinSqSpec (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D) else 0) := by
      funext i; by_cases hi : i < c.k <;> simp only [hi, ↓reduceIte]; rw [hD_t12 i hi]
    rw [hlog_eq] at hmax_u1
    have hcyc_sel : c.k * (664 + 7 * c.L_D) ≤ c.k * (716 + 7 * c.L_D) := Nat.mul_le_mul_left c.k (by omega)
    have r1_12 := ((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12
    have hrun := ((GuardedRunsLe.of_exact r1_12).thenDo ru1).thenDo (GuardedRunsLe.of_exact ((rv1.thenDo rv2).thenDo rpt))
    exact ⟨s2, s0_rel, hrun.mono (by omega) (by omega), hps2, hinv_s2, hs0_lt, fun h0' => absurd (h1.symm.trans h0') (by decide),
      hs2', hs3', hs4', hs5', fun _ => hmax_u1⟩

theorem da_stage2_cap_spec {regions image base c m s0 s2 s0_rel}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 s2)
    (hs0_lt : s0_rel < c.k) (hpc : s2.pc = pcAt (base + 43))
    (hs2 : s2.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s2.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hs4 : s2.getReg .x20 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D (c.a + s0_rel)))
    (hs5 : s2.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel))) :
    let k_out := c.k - s0_rel
    let a_act := c.a + s0_rel
    let d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D a_act else m.d_cap_buf
    ∃ s3 : State,
      GuardedRunsLe regions image s2 s3
        (14 + (3 + 8 * (k_out * c.L_D)) + (5 + k_out * (17 + 18 * c.L_D)))
        (14 + (3 + 8 * (k_out * c.L_D)) + (5 + k_out * (17 + 18 * c.L_D))) ∧
      s3.pc = pcAt (base + 56) ∧ DAInv c m s0 s3 ∧
      s3.getReg .x18 = BitVec.ofNat 64 k_out ∧ s3.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      s3.getReg .x20 = BitVec.ofNat 64 d_use ∧
      s3.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n a_act) ∧
      (∀ i < k_out, getU s3 (d_use + 8 * (i * c.L_D)) c.L_D =
        if c.enable_cap = 0 then getU s0 (dSubPtr m.D_base c.L_D a_act + 8 * (i * c.L_D)) c.L_D
        else min (getU s0 (dSubPtr m.D_base c.L_D a_act + 8 * (i * c.L_D)) c.L_D) (getU s0 m.tau_sq_ptr c.L_D)) := by
  dsimp only; have hsl := ctx.sl_b2; set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  have hpc0 : s2.pc = pcAt (base + 43 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 4) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  have hx5_v : t1.getReg .x5 = BitVec.ofNat 64 c.enable_cap := by rw [hx5_1, inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.hcap
  rcases ctx.hc.hcap_flag with hc0 | hc1
  · simp only [hc0, ↓reduceIte]
    obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, hc0, getReg_x0]) (pm_pcAt_br base (by omega) (by decide) (by decide))
    have hinv2 := inv.preserve ctx (MemExcept.of_mem_eq (hm2.trans hm1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ _ _ _ _ => (hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))
    refine ⟨t2, (GuardedRunsLe.of_exact (rt1.thenDo rt2)).mono (by omega) (by omega), hp2, hinv2,
      (hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2), (hr2 .x19).trans ((hr1 .x19 (by decide)).trans hs3),
      (hr2 .x20).trans ((hr1 .x20 (by decide)).trans hs4), (hr2 .x21).trans ((hr1 .x21 (by decide)).trans hs5), fun i hi => getU_congr fun w hw => ?_⟩
    rw [dSub_entry_eq, show m.D_base + 8 * ((a_act + i) * c.L_D) + 8 * w = m.D_base + 8 * ((a_act + i) * c.L_D + w) by omega]
    have hlt : (a_act + i) * c.L_D + w < c.n * c.L_D := by
      have := Nat.mul_le_mul_right c.L_D (show a_act + i + 1 ≤ c.n by have := ctx.hc.hak_le_n; omega); rw [Nat.succ_mul] at this; omega
    exact hinv2.d_rdW ctx hlt
  · simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, hc1, getReg_x0]; decide)
    have hx8_2 : t2.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr2 .x8).trans ((hr1 .x8 (by decide)).trans inv.hs0)
    obtain ⟨t3, rt3, hp3, hm3, hx10_3, hr3⟩ := step_ld_word (i := 20) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hdesc (by decide) (by decide) hx8_2 (by decide)
    obtain ⟨t4, rt4, hp4, hm4, hx11_4, hr4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
    obtain ⟨t5, rt5, hp5, hm5, hx5_5, hr5⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 ctx.hm.hdesc (by decide) (by decide) ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans hx8_2)) (by decide)
    obtain ⟨t6, rt6, hp6, hm6, hx12_6, hr6⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (by decide)
    obtain ⟨t7, rt7, hp7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    have hm7_2 : t7.mem = s2.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
    have hkd_le : k_out * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D (by omega)
    have hkd_pos : 0 < k_out * c.L_D := Nat.mul_pos (by omega) ctx.hc.hLD_pos
    have hkd_n : (a_act + k_out) * c.L_D ≤ c.n * c.L_D := Nat.mul_le_mul_right c.L_D (by have := ctx.hc.hak_le_n; omega)
    have hdisj_cD : m.d_cap_buf + 8 * (k_out * c.L_D) ≤ dSubPtr m.D_base c.L_D a_act ∨ dSubPtr m.D_base c.L_D a_act + 8 * (k_out * c.L_D) ≤ m.d_cap_buf := by
      by_contra h; push Not at h; unfold dSubPtr at h
      have h1' : InRange (max m.d_cap_buf (dSubPtr m.D_base c.L_D a_act)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by
        unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_n; omega
      exact ctx.hm.hro_D _ h1' (Or.inr (Or.inl ⟨hc1, by unfold dSubPtr; omega, by unfold dSubPtr; omega⟩))
    have hsl_cp := ctx.sl_sub.2.1
    have hdcap_m : BufOk regions (maskImage image (base + daOffCopy) biCopyCode.length) m.d_cap_buf (k_out * c.L_D) true := (ctx.hm.hdcap hc1).sub (off := 0) (by omega)
    have hD_m : BufOk regions (maskImage image (base + daOffCopy) biCopyCode.length) (dSubPtr m.D_base c.L_D a_act) (k_out * c.L_D) false := dSub_trim_buf ctx.hm.hD ctx.hc.hak_le_n hs0_lt
    have hkLD_lt : k_out * c.L_D < 2 ^ 61 := by
      have := Nat.mul_le_mul (show k_out ≤ 2 ^ 15 by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega) (show c.L_D ≤ 2 ^ 12 by have := ctx.hc.hLD_bound; omega); omega
    obtain ⟨u1, ru1_m, hpu1, hnt_u1, hmem_u1, hcp_u1⟩ :=
      biCopy_spec (ret := base + 50) (sliceAt_maskImage hsl_cp) hdcap_m hD_m (Or.inr hdisj_cD) hkLD_lt (da_base_lt ctx.hbase (by decide)) hp7 (by rw [hx1_7])
        ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans (hx10_3.trans ((by unfold rdW MachineState.getMem; rw [hm2, hm1] : rdW t2 _ = rdW s2 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hdcap_buf)))))))
        ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans (hx11_4.trans ((hr3 .x20 (by decide)).trans ((hr2 .x20).trans ((hr1 .x20 (by decide)).trans hs4)))))))
        (by rw [hr7 .x12 (by decide), hx12_6, hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18, hr1 .x18 (by decide), hs2, hx5_5,
            show rdW t4 _ = rdW s2 _ by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1], inv.desc_rdW ctx (by decide), ctx.hdesc.hLD, pm_mul_bv])
    obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_cp biCopyCode_preservesSp ru1_m
      (fun r hr => hnt_u1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
    have hinv_u1 := inv.preserve ctx ((MemExcept.of_mem_eq hm7_2 _).trans (MemExcept.of_memOnlyIn (P := fun a => InRange a m.d_cap_buf (m.d_cap_buf + 8 * (k_out * c.L_D))) hmem_u1 (fun _ h1 h2 => ⟨h1, h2⟩)))
      (fun a ⟨h1', h2'⟩ => Or.inr (Or.inl ⟨hc1, h1', by omega⟩))
      (fun a ⟨h1', h2'⟩ ⟨h3, h4⟩ => by rcases ctx.hm.hdisj_dcap_w hc1 with hd | hd <;> (try unfold DualACompressCfg.workWords at hd) <;> omega)
      (fun r hr h1' _ _ _ _ => (hfull_u1 r hr).trans ((hr7 r h1').trans ((hr6 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hr5 r (fullCalleeSaved_ne_temp hr).1).trans ((hr4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans ((hr3 r (fullCalleeSaved_ne_temp hr).2.2.2.1).trans ((hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))))))))
    have hpu1' : u1.pc = pcAt (base + 43 + 7) := by simpa only [Nat.add_assoc] using hpu1
    obtain ⟨q1, rq1, hpq1, hmq1, hx20_q1, hrq1⟩ := step_ld_word (i := 20) (fetch_of_slice hsl (k := 7) (by decide) hpu1') hpu1' ctx.hm.hdesc (by decide) (by decide) hinv_u1.hs0 (by decide)
    obtain ⟨q2, rq2, hpq2, hmq2, hx10_q2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpq1) hpq1 (by decide)
    obtain ⟨q3, rq3, hpq3, hmq3, hx11_q3, hrq3⟩ := step_ld_word (i := 18) (fetch_of_slice hsl (k := 9) (by decide) hpq2) hpq2 ctx.hm.hdesc (by decide) (by decide) ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hinv_u1.hs0)) (by decide)
    obtain ⟨q4, rq4, hpq4, hmq4, hx12_q4, hrq4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hpq3) hpq3 (by decide)
    obtain ⟨q5, rq5, hpq5, hmq5, hx13_q5, hrq5⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 11) (by decide) hpq4) hpq4 ctx.hm.hdesc (by decide) (by decide) ((hrq4 .x8 (by decide)).trans ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hinv_u1.hs0)))) (by decide)
    obtain ⟨q6, rq6, hpq6, hmq6, hx1_q6, hrq6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpq5) hpq5 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    have hmq6_u1 : q6.mem = u1.mem := hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))
    have hdisj_ctau : m.d_cap_buf + 8 * (k_out * c.L_D) ≤ m.tau_sq_ptr ∨ m.tau_sq_ptr + 8 * c.L_D ≤ m.d_cap_buf := by
      by_contra h; push Not at h
      exact ctx.hm.hro_tau hc1 (max m.d_cap_buf m.tau_sq_ptr) ⟨by have := ctx.hc.hLD_pos; omega, by have := ctx.hc.hLD_pos; omega⟩ (Or.inr (Or.inl ⟨hc1, by omega, by omega⟩))
    have hsl_cap := ctx.sl_sub.2.2.1
    have hdcap_c : BufOk regions (maskImage image (base + daOffCap) dualCapClampCode.length) m.d_cap_buf (k_out * c.L_D) true := (ctx.hm.hdcap hc1).sub (off := 0) (by omega)
    have htau_c : BufOk regions (maskImage image (base + daOffCap) dualCapClampCode.length) m.tau_sq_ptr c.L_D false := ctx.hm.htau hc1
    have hx18_u1 : u1.getReg .x18 = BitVec.ofNat 64 k_out :=
      (hfull_u1 .x18 (Or.inr (by decide))).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2)))))))
    have hx20_q1' : q1.getReg .x20 = BitVec.ofNat 64 m.d_cap_buf := hx20_q1.trans ((hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hdcap_buf)
    obtain ⟨s3, rs3_m, hps3, hcs3, hmem3, hcap_s3⟩ :=
      dualCapClamp_spec (ret := base + 56) (sliceAt_maskImage hsl_cap) hdcap_c htau_c hdisj_ctau
        (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega) (by have := ctx.hc.hLD_bound; omega)
        (da_base_lt ctx.hbase (by decide)) hpq6 (by rw [hx1_q6])
        ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans (hx10_q2.trans hx20_q1')))))
        ((hrq6 .x11 (by decide)).trans ((hrq5 .x11 (by decide)).trans ((hrq4 .x11 (by decide)).trans (hx11_q3.trans ((by unfold rdW MachineState.getMem; rw [hmq2, hmq1] : rdW q2 _ = rdW u1 _).trans ((hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.htau_ptr))))))
        ((hrq6 .x12 (by decide)).trans ((hrq5 .x12 (by decide)).trans (hx12_q4.trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans hx18_u1))))))
        ((hrq6 .x13 (by decide)).trans (hx13_q5.trans ((by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1] : rdW q4 _ = rdW u1 _).trans ((hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hLD))))
    obtain ⟨rs3, hfull3⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_cap dualCapClampCode_preservesSp rs3_m hcs3
    have hinv_s3 := hinv_u1.preserve ctx ((MemExcept.of_mem_eq hmq6_u1 _).trans (MemExcept.of_memOnlyIn (P := fun a => InRange a m.d_cap_buf (m.d_cap_buf + 8 * (k_out * c.L_D))) hmem3 (fun _ h1 h2 => ⟨h1, h2⟩)))
      (fun a ⟨h1', h2'⟩ => Or.inr (Or.inl ⟨hc1, h1', by omega⟩))
      (fun a ⟨h1', h2'⟩ ⟨h3, h4⟩ => by rcases ctx.hm.hdisj_dcap_w hc1 with hd | hd <;> (try unfold DualACompressCfg.workWords at hd) <;> omega)
      (fun r hr h1' _ _ h20 _ => (hfull3 r hr).trans ((hrq6 r h1').trans ((hrq5 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.1).trans ((hrq4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hrq3 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans ((hrq2 r (fullCalleeSaved_ne_temp hr).2.2.2.1).trans (hrq1 r h20)))))))
    have r1_7 := (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
    have rq1_6 := ((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6
    have hrun := (((GuardedRunsLe.of_exact r1_7).thenDo ru1).thenDo (GuardedRunsLe.of_exact rq1_6)).thenDo rs3
    refine ⟨s3, hrun.mono (by omega) (by omega), hps3, hinv_s3,
      (hfull3 .x18 (Or.inr (by decide))).trans ((hrq6 .x18 (by decide)).trans ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans hx18_u1)))))),
      (hfull3 .x19 (Or.inr (by decide))).trans ((hrq6 .x19 (by decide)).trans ((hrq5 .x19 (by decide)).trans ((hrq4 .x19 (by decide)).trans ((hrq3 .x19 (by decide)).trans ((hrq2 .x19 (by decide)).trans ((hrq1 .x19 (by decide)).trans ((hfull_u1 .x19 (Or.inr (by decide))).trans ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hs3)))))))))))))),
      (hfull3 .x20 (Or.inr (by decide))).trans ((hrq6 .x20 (by decide)).trans ((hrq5 .x20 (by decide)).trans ((hrq4 .x20 (by decide)).trans ((hrq3 .x20 (by decide)).trans ((hrq2 .x20 (by decide)).trans hx20_q1'))))),
      (hfull3 .x21 (Or.inr (by decide))).trans ((hrq6 .x21 (by decide)).trans ((hrq5 .x21 (by decide)).trans ((hrq4 .x21 (by decide)).trans ((hrq3 .x21 (by decide)).trans ((hrq2 .x21 (by decide)).trans ((hrq1 .x21 (by decide)).trans ((hfull_u1 .x21 (Or.inr (by decide))).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hs5)))))))))))))),
      fun i hi => ?_⟩
    have hci := hcap_s3 i hi
    rw [show 8 * c.L_D * i = 8 * (i * c.L_D) by ring] at hci
    rw [hci]
    have hcopy_i : getU q6 (m.d_cap_buf + 8 * (i * c.L_D)) c.L_D = getU s0 (dSubPtr m.D_base c.L_D a_act + 8 * (i * c.L_D)) c.L_D :=
      getU_congr_ptr fun w hw => by
        have hidx : i * c.L_D + w < k_out * c.L_D := by
          have := Nat.mul_le_mul_right c.L_D (show i + 1 ≤ k_out by omega); rw [Nat.succ_mul] at this; omega
        rw [show rdW q6 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmq6_u1],
            show m.d_cap_buf + 8 * (i * c.L_D) + 8 * w = m.d_cap_buf + 8 * (i * c.L_D + w) by omega,
            hcp_u1 (i * c.L_D + w) hidx,
            show rdW t7 _ = rdW s2 _ by unfold rdW MachineState.getMem; rw [hm7_2],
            show dSubPtr m.D_base c.L_D a_act + 8 * (i * c.L_D + w) = m.D_base + 8 * ((a_act + i) * c.L_D + w) by unfold dSubPtr; ring,
            show dSubPtr m.D_base c.L_D a_act + 8 * (i * c.L_D) + 8 * w = m.D_base + 8 * ((a_act + i) * c.L_D + w) by unfold dSubPtr; ring]
        have hlt : (a_act + i) * c.L_D + w < c.n * c.L_D := by
          have := Nat.mul_le_mul_right c.L_D (show a_act + i + 1 ≤ c.n by have := ctx.hc.hak_le_n; omega); rw [Nat.succ_mul] at this; omega
        exact inv.d_rdW ctx hlt
    have htau_q6 : getU q6 m.tau_sq_ptr c.L_D = getU s0 m.tau_sq_ptr c.L_D :=
      getU_congr fun w hw => by
        rw [show rdW q6 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmq6_u1]]
        exact hinv_u1.tau_rdW ctx hc1 hw
    rw [hcopy_i, htau_q6]

private theorem da_stage3_scale_ok {regions image base c m s0 s0_rel best}
    (ctx : DACtx regions image base c m s0) (hs0_lt : s0_rel < c.k) (hbest : best < c.k - s0_rel) :
    let k_out := c.k - s0_rel
    let d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf
    let sm : ScaleMem := { desc_ptr := m.subDescPtr, D_ptr := d_use, d_ref_ptr := d_use + 8 * c.L_D * best, H_ptr := m.H_ptr, d_out_ptr := m.d_buf, scratch_ptr := m.subScrPtr }
    sm.Ok regions (maskImage image (base + daOffScale) dualScalePrepCode.length) (c.scaleCfg k_out) := by
  dsimp only
  set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  set d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D a_act else m.d_cap_buf
  set sc := c.scaleCfg k_out
  have ⟨hsd, _, hscr⟩ := ctx.work_sub_ok
  have hscr_le : sc.scratchWords ≤ c.subScratchWords := le_max_left _ _
  have hkd_le : k_out * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D (by omega)
  have hku0_le : k_out * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega)
  have hbest_le : (best + 1) * c.L_D ≤ k_out * c.L_D := Nat.mul_le_mul_right c.L_D hbest
  rw [Nat.succ_mul] at hbest_le
  have hD_buf : BufOk regions (maskImage image (base + daOffScale) dualScalePrepCode.length) d_use (k_out * c.L_D) false := by
    rcases ctx.hc.hcap_flag with hc0 | hc1
    · dsimp only [d_use]; simp only [hc0, ↓reduceIte]; exact dSub_trim_buf ctx.hm.hD ctx.hc.hak_le_n hs0_lt
    · dsimp only [d_use]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact (ctx.hm.hdcap hc1).toRead.sub (off := 0) (by omega)
  have href_buf : BufOk regions (maskImage image (base + daOffScale) dualScalePrepCode.length) (d_use + 8 * c.L_D * best) c.L_D false := by
    rw [show d_use + 8 * c.L_D * best = d_use + 8 * (best * c.L_D) by ring]; exact hD_buf.sub (by omega)
  have hpos_du : 0 < k_out * c.L_u0 := Nat.mul_pos (by omega) (by unfold DualACompressCfg.L_u0; have := ctx.hc.hLZ_pos; omega)
  have hpos_kd : 0 < k_out * c.L_D := Nat.mul_pos (by omega) ctx.hc.hLD_pos
  have hpos_scr : 0 < sc.scratchWords := by unfold ScaleCfg.scratchWords; omega
  have hkd_n : (a_act + k_out) * c.L_D ≤ c.n * c.L_D := Nat.mul_le_mul_right c.L_D (by have := ctx.hc.hak_le_n; omega)
  have hdisj_oD : m.d_buf + 8 * (k_out * c.L_u0) ≤ d_use ∨ d_use + 8 * (k_out * c.L_D) ≤ m.d_buf := by
    rcases ctx.hc.hcap_flag with hc0 | hc1
    · dsimp only [d_use]; simp only [hc0, ↓reduceIte]; by_contra h; push Not at h; unfold dSubPtr at h
      have h1' : InRange (max m.d_buf (dSubPtr m.D_base c.L_D a_act)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by
        unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_n; omega
      exact ctx.hm.hro_D _ h1' (Or.inr (Or.inr (Or.inl ⟨by unfold dSubPtr; omega, by unfold dSubPtr; omega⟩)))
    · dsimp only [d_use]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rcases ctx.hm.hdisj_dcap_d hc1 with h | h <;> [right; left] <;> omega
  have hdisj_sD : m.subScrPtr + 8 * sc.scratchWords ≤ d_use ∨ d_use + 8 * (k_out * c.L_D) ≤ m.subScrPtr := by
    rcases ctx.hc.hcap_flag with hc0 | hc1
    · dsimp only [d_use]; simp only [hc0, ↓reduceIte]; by_contra h; push Not at h; unfold dSubPtr at h
      have h1' : InRange (max m.subScrPtr (dSubPtr m.D_base c.L_D a_act)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by
        unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_n; omega
      exact ctx.hm.hro_D _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualACompressMem.subScrPtr at h ⊢; unfold dSubPtr; omega, by unfold DualACompressMem.subScrPtr at h ⊢; unfold dSubPtr DualACompressCfg.workWords; omega⟩))))))
    · dsimp only [d_use]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rcases ctx.hm.hdisj_dcap_w hc1 with h | h <;> [right; left] <;> unfold DualACompressMem.subScrPtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> omega
  have hku0_le' : k_out * (c.L_Z + c.L_res) ≤ c.k * (c.L_Z + c.L_res) := hku0_le
  have hpos_du' : 0 < k_out * (c.L_Z + c.L_res) := hpos_du
  have hsd_m : BufOk regions (maskImage image (base + daOffScale) dualScalePrepCode.length) m.subDescPtr 11 false :=
    hsd.toRead.sub (off := 0) (n := 11) (by decide)
  have hd_m : BufOk regions (maskImage image (base + daOffScale) dualScalePrepCode.length) m.d_buf (k_out * sc.L_u0) true :=
    ctx.hm.hd.sub (off := 0) (by dsimp only [sc, DualACompressCfg.scaleCfg, ScaleCfg.L_u0]; unfold DualACompressCfg.L_u0; omega)
  have hscr_m : BufOk regions (maskImage image (base + daOffScale) dualScalePrepCode.length) m.subScrPtr sc.scratchWords true :=
    hscr.sub (off := 0) (by omega)
  refine ⟨hsd_m, hD_buf, href_buf, ctx.hm.hH, hd_m, hscr_m, ?_, ?_, hdisj_oD, hdisj_sD, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [sc, DualACompressCfg.scaleCfg, ScaleCfg.L_u0]
    rcases ctx.hm.hdisj_d_w with h | h <;> [left; right] <;> unfold DualACompressMem.subDescPtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> (try unfold DualACompressCfg.L_u0 at h) <;> omega
  · right; dsimp only; unfold DualACompressMem.subDescPtr DualACompressMem.subScrPtr; omega
  · have : 8 * c.L_D * best = 8 * (best * c.L_D) := by ring
    dsimp only [sc, DualACompressCfg.scaleCfg, ScaleCfg.L_u0] at hdisj_oD ⊢
    unfold DualACompressCfg.L_u0 at hdisj_oD
    rcases hdisj_oD with h | h <;> [left; right] <;> omega
  · have : 8 * c.L_D * best = 8 * (best * c.L_D) := by ring
    dsimp only [sc, DualACompressCfg.scaleCfg] at hdisj_sD ⊢
    rcases hdisj_sD with h | h <;> [left; right] <;> omega
  · dsimp only [sc, DualACompressCfg.scaleCfg, ScaleCfg.L_u0]
    by_contra h; push Not at h
    exact ctx.hm.hro_H (max m.d_buf m.H_ptr) ⟨by have := ctx.hc.hLZ_pos; omega, by have := ctx.hc.hLZ_pos; omega⟩ (Or.inr (Or.inr (Or.inl ⟨by omega, by unfold DualACompressCfg.L_u0; omega⟩)))
  · dsimp only [sc, DualACompressCfg.scaleCfg] at hscr_le hpos_scr ⊢
    by_contra h; push Not at h
    exact ctx.hm.hro_H (max m.subScrPtr m.H_ptr) ⟨by have := ctx.hc.hLZ_pos; omega, by have := ctx.hc.hLZ_pos; omega⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualACompressMem.subScrPtr at h ⊢; omega, by unfold DualACompressMem.subScrPtr at h; unfold DualACompressMem.subScrPtr DualACompressCfg.workWords; omega⟩))))))
  · dsimp only [sc, DualACompressCfg.scaleCfg, ScaleCfg.L_u0] at hscr_le ⊢
    rcases ctx.hm.hdisj_d_w with h | h <;> [left; right] <;> unfold DualACompressMem.subScrPtr at * <;> (try unfold DualACompressCfg.workWords at h) <;> (try unfold DualACompressCfg.L_u0 at h) <;> omega

theorem da_stage3_ext_scale_spec {regions image base c m s0 s3 s0_rel}
    (ctx : DACtx regions image base c m s0) (inv : DAInv c m s0 s3)
    (hs0_lt : s0_rel < c.k) (hpc : s3.pc = pcAt (base + 56))
    (hs2 : s3.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s3.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hs4 : s3.getReg .x20 = BitVec.ofNat 64 (if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf))
    (hs5 : s3.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel)))
    (hH_pos : 0 < getU s0 m.H_ptr c.L_Z) (hH_lt : getU s0 m.H_ptr c.L_Z < 2 ^ (64 * c.L_Z - 1))
    (hD_pos : ∀ i < c.k - s0_rel, 0 < getU s3 ((if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf) + 8 * (i * c.L_D)) c.L_D) :
    let k_out := c.k - s0_rel
    let d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf
    let d_max := (Finset.range k_out).sup (fun i => getU s3 (d_use + 8 * (i * c.L_D)) c.L_D)
    ∃ s4 : State,
      GuardedRunsLe regions image s3 s4
        (25 + findExtremumCyc k_out c.L_D + scaleTotalCyc (c.scaleCfg k_out))
        (25 + findExtremumCyc k_out c.L_D + scaleTotalCyc (c.scaleCfg k_out)) ∧
      s4.pc = pcAt (base + 81) ∧ DAInv c m s0 s4 ∧
      s4.getReg .x18 = BitVec.ofNat 64 k_out ∧ s4.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      s4.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n (c.a + s0_rel)) ∧
      (∀ i < k_out, getS s4 (m.d_buf + 8 * (i * c.L_u0)) c.L_u0 =
        ((getU s0 m.H_ptr c.L_Z * Nat.sqrt ((2 ^ (128 * c.w_sqrt) * getU s3 (d_use + 8 * (i * c.L_D)) c.L_D) / d_max) * 2 ^ (64 * (c.L_res - c.w_sqrt)) : Nat) : Int)) := by
  dsimp only; have hsl := ctx.sl_b3
  set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  set d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D a_act else m.d_cap_buf
  have hpc0 : s3.pc = pcAt (base + 56 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hm1, hx10_1, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨t2, rt2, hp2, hm2, hx11_2, hr2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx12_3, hr3⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hdesc (by decide) (by decide) ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)) (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx13_4, hr4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
  rw [sext12_zero] at hx13_4
  obtain ⟨t5, rt5, hp5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm5_3 : t5.mem = s3.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hsl_ext := ctx.sl_sub.2.2.2.1
  have hD_ext : BufOk regions (maskImage image (base + daOffExt) dualFindExtremumCode.length) d_use (k_out * c.L_D) false := by
    have hkd_le : k_out * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D (by omega)
    rcases ctx.hc.hcap_flag with hc0 | hc1
    · dsimp only [d_use]; simp only [hc0, ↓reduceIte]; exact dSub_trim_buf ctx.hm.hD ctx.hc.hak_le_n hs0_lt
    · dsimp only [d_use]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact (ctx.hm.hdcap hc1).toRead.sub (off := 0) (by omega)
  obtain ⟨u1, best, ru1_m, hpu1, hmu1, hcs_u1, hbest_lt, _, hx11_u1, hmax_u1, _⟩ :=
    dualFindExtremum_spec (ret := base + 61) (sliceAt_maskImage hsl_ext) hD_ext
      (by omega) (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega)
      ctx.hc.hLD_pos (by have := ctx.hc.hLD_bound; omega) (Or.inl rfl)
      (da_base_lt ctx.hbase (by decide)) hp5 (by rw [hx1_5])
      ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans (hx10_1.trans hs4)))))
      ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans (hx11_2.trans ((hr1 .x18 (by decide)).trans hs2)))))
      ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans (hx12_3.trans ((by unfold rdW MachineState.getMem; rw [hm2, hm1] : rdW t2 _ = rdW s3 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLD)))))
      ((hr5 .x13 (by decide)).trans hx13_4)
  obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_ext dualFindExtremumCode_preservesSp ru1_m hcs_u1
  have hmu1_3 : u1.mem = s3.mem := hmu1.trans hm5_3
  have hinv_u1 := inv.preserve ctx (MemExcept.of_mem_eq hmu1_3 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr h1' _ _ _ _ => (hfull_u1 r hr).trans ((hr5 r h1').trans ((hr4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.1).trans ((hr3 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hr2 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans (hr1 r (fullCalleeSaved_ne_temp hr).2.2.2.1))))))
  have hpu1' : u1.pc = pcAt (base + 56 + 5) := by simpa only [Nat.add_assoc] using hpu1
  -- Build 11-dword `ScaleMem` descriptor at `s6 = subDescPtr` (`61..80`)
  obtain ⟨q0, rq0, hpq0, hw0, hf0, hrq0, hinv0⟩ := da_sd_sub ctx hinv_u1 (dstIdx := 0) (fetch_of_slice hsl (k := 5) (by decide) hpu1') hpu1' (by decide)
  obtain ⟨q1, rq1, hpq1, hw1, _, hf1, hrq1, hinv1⟩ := da_copy_desc_to_sub ctx hinv0 hsl (off := 6) (srcIdx := 6) (dstIdx := 1) (fetch_of_slice hsl (k := 6) (by decide) hpq0) (fun u hu => fetch_of_slice hsl (k := 7) (by decide) hu) hpq0 (by decide) (by decide)
  obtain ⟨q2, rq2, hpq2, hw2, _, hf2, hrq2, hinv2⟩ := da_copy_desc_to_sub ctx hinv1 hsl (off := 8) (srcIdx := 7) (dstIdx := 2) (fetch_of_slice hsl (k := 8) (by decide) hpq1) (fun u hu => fetch_of_slice hsl (k := 9) (by decide) hu) hpq1 (by decide) (by decide)
  obtain ⟨q3, rq3, hpq3, hw3, _, hf3, hrq3, hinv3⟩ := da_copy_desc_to_sub ctx hinv2 hsl (off := 10) (srcIdx := 8) (dstIdx := 3) (fetch_of_slice hsl (k := 10) (by decide) hpq2) (fun u hu => fetch_of_slice hsl (k := 11) (by decide) hu) hpq2 (by decide) (by decide)
  obtain ⟨q4, rq4, hpq4, hw4, _, hf4, hrq4, hinv4⟩ := da_copy_desc_to_sub ctx hinv3 hsl (off := 12) (srcIdx := 9) (dstIdx := 4) (fetch_of_slice hsl (k := 12) (by decide) hpq3) (fun u hu => fetch_of_slice hsl (k := 13) (by decide) hu) hpq3 (by decide) (by decide)
  obtain ⟨q5, rq5, hpq5, hw5, hf5, hrq5, hinv5⟩ := da_sd_sub ctx hinv4 (dstIdx := 5) (fetch_of_slice hsl (k := 14) (by decide) hpq4) hpq4 (by decide)
  obtain ⟨q6, rq6, hpq6, hw6, hf6, hrq6, hinv6⟩ := da_sd_sub ctx hinv5 (dstIdx := 6) (fetch_of_slice hsl (k := 15) (by decide) hpq5) hpq5 (by decide)
  obtain ⟨q7, rq7, hpq7, hw7, hf7, hrq7, hinv7⟩ := da_sd_sub ctx hinv6 (dstIdx := 7) (fetch_of_slice hsl (k := 16) (by decide) hpq6) hpq6 (by decide)
  obtain ⟨q8, rq8, hpq8, hw8, _, hf8, hrq8, hinv8⟩ := da_copy_desc_to_sub ctx hinv7 hsl (off := 17) (srcIdx := 19) (dstIdx := 8) (fetch_of_slice hsl (k := 17) (by decide) hpq7) (fun u hu => fetch_of_slice hsl (k := 18) (by decide) hu) hpq7 (by decide) (by decide)
  obtain ⟨q9, rq9, hpq9, hw9, _, hf9, hrq9, hinv9⟩ := da_copy_desc_to_sub ctx hinv8 hsl (off := 19) (srcIdx := 21) (dstIdx := 9) (fetch_of_slice hsl (k := 19) (by decide) hpq8) (fun u hu => fetch_of_slice hsl (k := 20) (by decide) hu) hpq8 (by decide) (by decide)
  obtain ⟨q10a, rq10a, hpq10a, hmq10a, hx5_10a, hrq10a⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hpq9) hpq9 (by decide)
  have hinv10a := hinv9.preserve ctx (MemExcept.of_mem_eq hmq10a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr _ _ _ _ _ => hrq10a r (fullCalleeSaved_ne_temp hr).1)
  obtain ⟨q10, rq10b, hpq10, hw10, hf10, hrq10b, hinv10⟩ := da_sd_sub ctx hinv10a (dstIdx := 10) (fetch_of_slice hsl (k := 22) (by decide) (by simpa only [Nat.add_assoc] using hpq10a)) (by simpa only [Nat.add_assoc] using hpq10a) (by decide)
  obtain ⟨q11, rq11, hpq11, hmq11, hx10_11, hrq11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hpq10) hpq10 (by decide)
  obtain ⟨q12, rq12, hpq12, hmq12, hx1_12, hrq12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hpq11) hpq11 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv12 := hinv10.preserve ctx (MemExcept.of_mem_eq (hmq12.trans hmq11) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr h1' _ _ _ _ => (hrq12 r h1').trans (hrq11 r (fullCalleeSaved_ne_temp hr).2.2.2.1))
  let sc := c.scaleCfg k_out
  let sm : ScaleMem := { desc_ptr := m.subDescPtr, D_ptr := d_use, d_ref_ptr := d_use + 8 * c.L_D * best, H_ptr := m.H_ptr, d_out_ptr := m.d_buf, scratch_ptr := m.subScrPtr }
  have hsm_ok : sm.Ok regions (maskImage image (base + daOffScale) dualScalePrepCode.length) sc :=
    da_stage3_scale_ok ctx hs0_lt hbest_lt
  have hlt64 := ctx.work_sub_ok.1.lt_pow64
  have hsm_desc : sm.DescMatches sc q12 := by
    have hmeq : ∀ a, rdW q12 a = rdW q10 a := fun a => by unfold rdW MachineState.getMem; rw [hmq12, hmq11]
    have hmeq10a : ∀ a, rdW q10a a = rdW q9 a := fun a => by unfold rdW MachineState.getMem; rw [hmq10a]
    have hkeep_u1 : ∀ r, r = .x18 ∨ r = .x20 → u1.getReg r = s3.getReg r := fun r hr => by
      rcases hr with rfl | rfl <;> exact (hfull_u1 _ (Or.inr (by decide))).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans (hr1 _ (by decide))))))
    unfold ScaleMem.DescMatches; dsimp only [sc, sm, DualACompressCfg.scaleCfg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), show m.subDescPtr + 0 = m.subDescPtr + 8 * 0 by omega, hw0, hkeep_u1 .x18 (Or.inl rfl), hs2]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.subDescPtr + 8 = m.subDescPtr + 8 * 1 by omega, hw1]; exact ctx.hdesc.hLD
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.subDescPtr + 16 = m.subDescPtr + 8 * 2 by omega, hw2]; exact ctx.hdesc.hLZ
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.subDescPtr + 24 = m.subDescPtr + 8 * 3 by omega, hw3]; exact ctx.hdesc.hLres
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show m.subDescPtr + 32 = m.subDescPtr + 8 * 4 by omega, hw4]; exact ctx.hdesc.hwsqrt
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show m.subDescPtr + 40 = m.subDescPtr + 8 * 5 by omega, hw5, getReg_x0]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.subDescPtr + 48 = m.subDescPtr + 8 * 6 by omega, hw6, hrq5 .x20, hrq4 .x20 (by decide), hrq3 .x20 (by decide), hrq2 .x20 (by decide), hrq1 .x20 (by decide), hrq0 .x20, hkeep_u1 .x20 (Or.inr rfl), hs4]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show m.subDescPtr + 56 = m.subDescPtr + 8 * 7 by omega, hw7, hrq6 .x11, hrq5 .x11, hrq4 .x11 (by decide), hrq3 .x11 (by decide), hrq2 .x11 (by decide), hrq1 .x11 (by decide), hrq0 .x11, hx11_u1]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, hf9 _ (by omega) (by omega), show m.subDescPtr + 64 = m.subDescPtr + 8 * 8 by omega, hw8]; exact ctx.hdesc.hH_ptr
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq10a, show m.subDescPtr + 72 = m.subDescPtr + 8 * 9 by omega, hw9]; exact ctx.hdesc.hd_buf
    · rw [hmeq, show m.subDescPtr + 80 = m.subDescPtr + 8 * 10 by omega, hw10, hx5_10a, hinv9.hs1, da_sext12_256, bv64_add]
  have hmem_q12_s3 : MemOnlyIn s3 q12 m.subDescPtr (m.subDescPtr + 88) := fun a ha hd => by
    have hnw : ∀ j < 11, a ≠ m.subDescPtr + 8 * j := fun j hj heq => by omega
    rw [show rdW q12 a = rdW q10 a by unfold rdW MachineState.getMem; rw [hmq12, hmq11],
        hf10 a ha (hnw 10 (by decide)), show rdW q10a a = rdW q9 a by unfold rdW MachineState.getMem; rw [hmq10a],
        hf9 a ha (hnw 9 (by decide)), hf8 a ha (hnw 8 (by decide)), hf7 a ha (hnw 7 (by decide)),
        hf6 a ha (hnw 6 (by decide)), hf5 a ha (hnw 5 (by decide)), hf4 a ha (hnw 4 (by decide)),
        hf3 a ha (hnw 3 (by decide)), hf2 a ha (hnw 2 (by decide)), hf1 a ha (hnw 1 (by decide)),
        hf0 a ha (hnw 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hmu1_3]
  have hD_q12 : ∀ i < k_out, getU q12 (sm.dEntry sc i) c.L_D = getU s3 (d_use + 8 * (i * c.L_D)) c.L_D := fun i hi =>
    getU_congr fun w hw => hmem_q12_s3.rdW_eq (by have hlt := hsm_ok.hD.lt_pow64; have h1 := Nat.mul_le_mul_right c.L_D (show i + 1 ≤ k_out by omega); rw [Nat.succ_mul] at h1; dsimp only [ScaleMem.dEntry, sm, sc, DualACompressCfg.scaleCfg] at hlt ⊢; omega) (by
      have h1 := Nat.mul_le_mul_right c.L_D (show i + 1 ≤ k_out by omega); rw [Nat.succ_mul] at h1
      have hkd_le : k_out * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D (by omega)
      have hkd_n : (a_act + k_out) * c.L_D ≤ c.n * c.L_D := Nat.mul_le_mul_right c.L_D (by have := ctx.hc.hak_le_n; omega)
      rcases ctx.hc.hcap_flag with hc0 | hc1
      · dsimp only [ScaleMem.dEntry, sm, sc, d_use, DualACompressCfg.scaleCfg]; simp only [hc0, ↓reduceIte]
        by_contra h; push Not at h
        have hin : InRange (dSubPtr m.D_base c.L_D a_act + 8 * (i * c.L_D) + 8 * w) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by
          unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_n; omega
        exact ctx.hm.hro_D _ hin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualACompressMem.subDescPtr at h; unfold dSubPtr at h ⊢; omega, by unfold DualACompressMem.subDescPtr at h; unfold DualACompressCfg.workWords; unfold dSubPtr at h ⊢; omega⟩))))))
      · dsimp only [ScaleMem.dEntry, sm, sc, d_use, DualACompressCfg.scaleCfg]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rcases ctx.hm.hdisj_dcap_w hc1 with hd | hd <;> [left; right] <;> unfold DualACompressMem.subDescPtr at * <;> (try unfold DualACompressCfg.workWords at hd) <;> omega)
  have hH_q12 : getU q12 m.H_ptr c.L_Z = getU s0 m.H_ptr c.L_Z := getU_congr fun w hw => hinv12.H_rdW ctx hw
  have href_q12 : getU q12 sm.d_ref_ptr c.L_D = getU s3 (d_use + 8 * (best * c.L_D)) c.L_D := by
    rw [show sm.d_ref_ptr = sm.dEntry sc best by dsimp only [sm, ScaleMem.dEntry, sc, DualACompressCfg.scaleCfg]; ring]
    exact hD_q12 best hbest_lt
  have hmax_s3 : ∀ i < k_out, getU s3 (d_use + 8 * (i * c.L_D)) c.L_D ≤ getU s3 (d_use + 8 * (best * c.L_D)) c.L_D := fun i hi => by
    have h := hmax_u1 rfl i hi
    rw [show 8 * c.L_D * i = 8 * (i * c.L_D) by ring, show 8 * c.L_D * best = 8 * (best * c.L_D) by ring] at h
    exact (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm5_3]).symm.trans_le (h.trans_eq (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm5_3]))
  have hdmax_eq : getU s3 (d_use + 8 * (best * c.L_D)) c.L_D = (Finset.range k_out).sup (fun i => getU s3 (d_use + 8 * (i * c.L_D)) c.L_D) :=
    le_antisymm (Finset.le_sup (f := fun i => getU s3 (d_use + 8 * (i * c.L_D)) c.L_D) (Finset.mem_range.mpr hbest_lt))
      (Finset.sup_le fun i hi => hmax_s3 i (Finset.mem_range.mp hi))
  have hsl_sc := ctx.sl_sub.2.2.2.2.1
  obtain ⟨s4, rs4_m, hps4, hcs4, hmod4, hout4, _⟩ :=
    dualScalePrep_spec (ret := base + 81) (sliceAt_maskImage hsl_sc) (ctx.hc.scale_valid (by omega) (by omega)) hsm_ok hsm_desc
      (by rw [dualScalePrepCode_length]; exact da_base_add_lt ctx.hbase (by unfold daOffScale; decide))
      (da_base_lt ctx.hbase (by decide)) hpq12 (by rw [hx1_12])
      (by rw [hrq12 .x10 (by decide), hx10_11, hinv10.hs6])
      (by dsimp only [sm, sc, DualACompressCfg.scaleCfg]; rw [hH_q12]; exact hH_pos)
      (by dsimp only [sm, sc, DualACompressCfg.scaleCfg]; rw [hH_q12]; exact hH_lt)
      (fun i hi => by dsimp only [ScaleMem.dEntry, sm, sc, DualACompressCfg.scaleCfg] at hD_q12 ⊢; rw [hD_q12 i hi]; exact hD_pos i hi)
      (by dsimp only [sm, sc, DualACompressCfg.scaleCfg] at href_q12 ⊢; rw [href_q12]; exact hD_pos best hbest_lt)
      (fun i hi => ⟨fun _ => by dsimp only [ScaleMem.dEntry, sm, sc, DualACompressCfg.scaleCfg] at hD_q12 href_q12 ⊢; rw [hD_q12 i hi, href_q12]; exact hmax_s3 i hi, fun h1' => by dsimp only [DualACompressCfg.scaleCfg] at h1'; exact absurd h1' (by decide)⟩)
  obtain ⟨rs4, hfull4⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_sc dualScalePrepCode_preservesSp rs4_m hcs4
  have hscr_le : sc.scratchWords ≤ c.subScratchWords := le_max_left _ _
  have hku0_le : k_out * (c.L_Z + c.L_res) ≤ c.k * (c.L_Z + c.L_res) := Nat.mul_le_mul_right (c.L_Z + c.L_res) (by omega)
  have hinv_s4 := hinv12.preserve ctx hmod4
    (fun a ha => by
      unfold ScaleMem.ModRange at ha; dsimp only [sm, sc, DualACompressCfg.scaleCfg, ScaleCfg.L_u0] at ha hscr_le
      rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1', by unfold DualACompressCfg.L_u0; omega⟩))
      · right; right; right; right; right; right; unfold DualACompressMem.subScrPtr DualACompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1', h2'⟩ ha => by
      unfold ScaleMem.ModRange at ha; dsimp only [sm, sc, DualACompressCfg.scaleCfg, ScaleCfg.L_u0] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_d_w with hd | hd <;> (try unfold DualACompressCfg.workWords at hd) <;> (try unfold DualACompressCfg.L_u0 at hd) <;> omega
      · unfold DualACompressMem.subScrPtr at h3; omega)
    (fun r hr _ _ _ _ _ => hfull4 r hr)
  have r1_5 := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5
  have rq_a := (((((rq0.thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6
  have rq_b := ((((rq7.thenDo rq8).thenDo rq9).thenDo (rq10a.thenDo rq10b)).thenDo rq11).thenDo rq12
  have hrun := (((GuardedRunsLe.of_exact r1_5).thenDo ru1).thenDo (GuardedRunsLe.of_exact (rq_a.thenDo rq_b))).thenDo rs4
  have hkeep_q12 : ∀ r, r = .x18 ∨ r = .x19 ∨ r = .x21 → q12.getReg r = s3.getReg r := fun r hr => by
    rcases hr with rfl | rfl | rfl <;>
      exact (hrq12 _ (by decide)).trans ((hrq11 _ (by decide)).trans ((hrq10b _).trans ((hrq10a _ (by decide)).trans ((hrq9 _ (by decide)).trans ((hrq8 _ (by decide)).trans ((hrq7 _).trans ((hrq6 _).trans ((hrq5 _).trans ((hrq4 _ (by decide)).trans ((hrq3 _ (by decide)).trans ((hrq2 _ (by decide)).trans ((hrq1 _ (by decide)).trans ((hrq0 _).trans ((hfull_u1 _ (Or.inr (by decide))).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans (hr1 _ (by decide))))))))))))))))))))
  refine ⟨s4, hrun.mono (by omega) (by omega), hps4, hinv_s4,
    (hfull4 .x18 (Or.inr (by decide))).trans ((hkeep_q12 .x18 (Or.inl rfl)).trans hs2),
    (hfull4 .x19 (Or.inr (by decide))).trans ((hkeep_q12 .x19 (Or.inr (Or.inl rfl))).trans hs3),
    (hfull4 .x21 (Or.inr (by decide))).trans ((hkeep_q12 .x21 (Or.inr (Or.inr rfl))).trans hs5),
    fun i hi => ?_⟩
  have ho := hout4 i hi
  unfold scaleEntryVal ScaleMem.outEntry at ho
  dsimp only [ScaleMem.dEntry, sc, sm, DualACompressCfg.scaleCfg, ScaleCfg.L_u0] at ho hD_q12 href_q12
  simp only [↓reduceIte] at ho
  rw [ho, hH_q12, hD_q12 i hi, href_q12, hdmax_eq]

end Compressor.Adapters
