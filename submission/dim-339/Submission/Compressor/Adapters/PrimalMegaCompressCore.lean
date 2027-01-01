import Submission.Compressor.Adapters.JalrWrap
import Submission.Compressor.Adapters.YukonFormat
import Submission.Compressor.Adapters.StridedWindow
import Submission.Compressor.Primal.PrefixFloor
import Submission.Compressor.Dual.ScaleIsqrtCore

/-!
# Primal 2-Call `JALR` Compression Mega-Wrapper Core (`Compressor.Adapters.PrimalMegaCompressCore`)

Defines the single-call, zero-stack, 100%-relocatable `JALR x0, ra, 0` compression bundle
`primalCompressBundleCode` (1,245 RV64IM instructions), its configuration/memory descriptors
(`PrimalCompressCfg`, `PrimalCompressMem`), persistent driver invariant (`PMCtx`, `PMInv`),
and verified Stages 0–3 (`prologue`, optional `prefixSelect`, `diagIsqrt`, optional `diagFloorMax`
vs zero-copy `dualFindExtremum`). Stages 4–7 and the master `primalCompressJalr_spec` live in
`Compressor.Adapters.PrimalMegaCompress`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open Matrix

-- =====================================================================
-- Section 1: Generic Driver Helpers & `codePreservesSp` Proofs
-- =====================================================================

theorem pm_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem pm_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem pm_mul_bv (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem pm_sub_bv {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

theorem pm_slli3 {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n <<< (3#6).toNat = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
      show (3#6).toNat = 3 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  ring

theorem pm_sext12 (n : Nat) (hn : n < 2048) :
    signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  unfold signExtend12
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)

theorem pm_base_lt {base n : Nat} (hb : 0x1000 + 4 * (base + 1245) < 2 ^ 64) (hn : n ≤ 1245) :
    0x1000 + 4 * (base + n) < 2 ^ 64 := by omega

theorem pm_base_add_lt {base a b : Nat} (hb : 0x1000 + 4 * (base + 1245) < 2 ^ 64) (hn : a + b ≤ 1245) :
    0x1000 + 4 * (base + a + b) < 2 ^ 64 := by omega

theorem pm_sext12_56 : signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 := by decide
theorem pm_sext12_184 : signExtend12 (184 : BitVec 12) = BitVec.ofNat 64 184 := by decide
theorem pm_sext12_240 : signExtend12 (240 : BitVec 12) = BitVec.ofNat 64 240 := by decide

theorem fullCalleeSaved_ne_temp {r : Reg} (hr : IsFullCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
  rcases hr with rfl | hcs
  · decide
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Single-instruction `LD rd, rs1, 8*i` reading from an aligned `BufOk` buffer. -/
theorem step_ld_word {regions : MemoryRegions} {image : Image} {s : State}
    {idx ptr L i : Nat} {rd rs1 : Reg}
    (hfetch : fetch image s = some (.base (.LD rd rs1 (BitVec.ofNat 12 (8 * i)))))
    (hpc : s.pc = pcAt idx) (hbuf : BufOk regions image ptr L false) (hi : i < L)
    (hi_imm : 8 * i < 2048) (hrs1 : s.getReg rs1 = BitVec.ofNat 64 ptr) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧ s'.pc = pcAt (idx + 1) ∧
      s'.mem = s.mem ∧ s'.getReg rd = rdW s (ptr + 8 * i) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_ld_buf_ex hfetch hpc hbuf hi (by rw [hrs1, pm_sext12 _ hi_imm, bv64_add]) hrd

/-- Single-instruction `SD rs1, rs2, 8*i` writing into an aligned `BufOk` buffer. -/
theorem step_sd_word {regions : MemoryRegions} {image : Image} {s : State}
    {idx ptr L i : Nat} {rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.SD rs1 rs2 (BitVec.ofNat 12 (8 * i)))))
    (hpc : s.pc = pcAt idx) (hbuf : BufOk regions image ptr L true) (hi : i < L)
    (hi_imm : 8 * i < 2048) (hrs1 : s.getReg rs1 = BitVec.ofNat 64 ptr) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧ s'.pc = pcAt (idx + 1) ∧
      rdW s' (ptr + 8 * i) = s.getReg rs2 ∧
      (∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * i → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_sd_buf_ex hfetch hpc hbuf hi (by rw [hrs1, pm_sext12 _ hi_imm, bv64_add])

theorem prefixSelectCode_preservesSp : codePreservesSp prefixSelectCode = true := by
  unfold prefixSelectCode
  exact codePreservesSp_append (codePreservesSp_append (by decide) (by decide)) (by decide)

theorem diagIsqrtCode_preservesSp : codePreservesSp diagIsqrtCode = true := by
  unfold diagIsqrtCode
  exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
    (codePreservesSp_append (codePreservesSp_append (by decide) (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)

theorem diagFloorMaxCode_preservesSp : codePreservesSp diagFloorMaxCode = true := by
  unfold diagFloorMaxCode
  exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
    (codePreservesSp_append (codePreservesSp_append (by decide) (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)

theorem dualFindExtremumCode_preservesSp : codePreservesSp dualFindExtremumCode = true := by
  decide

theorem diagScaleCode_preservesSp : codePreservesSp diagScaleCode = true := by
  unfold diagScaleCode
  exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
    (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
      (codePreservesSp_append (codePreservesSp_append (by decide) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)

-- =====================================================================
-- Section 2: `PrimalCompressCfg`, `PrimalCompressMem`, & Bundle (1,245 instrs)
-- =====================================================================

/-- Configuration parameters for the single-call `primalCompressJalr` mega-wrapper
operating zero-copy on host window `[a, a + k)` inside an `n × n` Cholesky table. -/
structure PrimalCompressCfg where
  n            : Nat
  a            : Nat
  k            : Nat
  enable_trim  : Nat
  enable_floor : Nat
  enable_ulo   : Nat
  L_D          : Nat
  shiftQ       : Nat
  L_r          : Nat
  L_Z          : Nat
  L_res        : Nat
  L_mu_hi      : Nat
  w_hi         : Nat
  L_mu_lo      : Nat
  w_lo         : Nat
  L_acc        : Nat
  L_out        : Nat
  deriving DecidableEq, Repr

namespace PrimalCompressCfg

abbrev L_u0 (c : PrimalCompressCfg) : Nat := c.L_Z + c.L_res

def isqrtCfg (c : PrimalCompressCfg) (k_out : Nat) : DiagIsqrtCfg :=
  { k := k_out, L_D := c.L_D, shiftQ := c.shiftQ, L_r := c.L_r }

def floorCfg (c : PrimalCompressCfg) (k_out : Nat) : DiagFloorCfg :=
  { k := k_out, L_r := c.L_r }

def scaleCfg (c : PrimalCompressCfg) (k_out : Nat) : DiagScaleCfg :=
  { k := k_out, L_r := c.L_r, L_res := c.L_res, L_u0 := c.L_u0 }

def crCfg (c : PrimalCompressCfg) (k_out : Nat) : CompRoundStridedCfg :=
  { base := { k := k_out, L_Z := c.L_Z, L_res := c.L_res, L_mu_hi := c.L_mu_hi,
              w_hi := c.w_hi, L_mu_lo := c.L_mu_lo, w_lo := c.w_lo, L_acc := c.L_acc }
    row_stride_hi := c.n
    row_stride_lo := if c.enable_ulo = 0 then c.n else k_out }

def subScratchWords (c : PrimalCompressCfg) : Nat :=
  max (c.isqrtCfg c.k).scratchWords
    (max DiagFloorCfg.scratchWords
      (max (c.scaleCfg c.k).scratchWords (c.crCfg c.k).scratchWords))

/-- Total 64-bit words required at `work_ptr`: `30` driver/sub-descriptor/save words
plus peak reusable sub-kernel scratch. -/
def workWords (c : PrimalCompressCfg) : Nat :=
  30 + c.subScratchWords

structure Valid (c : PrimalCompressCfg) : Prop where
  hk_pos      : 1 ≤ c.k
  hak_le_n    : c.a + c.k ≤ c.n
  hn_bound    : c.n ≤ 2048
  htrim_flag  : c.enable_trim = 0 ∨ c.enable_trim = 1
  hfloor_flag : c.enable_floor = 0 ∨ c.enable_floor = 1
  hulo_flag   : c.enable_ulo = 0 ∨ c.enable_ulo = 1
  hLD_pos     : 1 ≤ c.L_D
  hLD_bound   : c.L_D ≤ 2048
  hLr_pos     : 1 ≤ c.L_r
  hrad_fit    : c.shiftQ + c.L_D ≤ 2 * c.L_r
  hLr_bound   : c.L_r < 2 ^ 18
  hLZ_pos     : 1 ≤ c.L_Z
  hLres_pos   : 1 ≤ c.L_res
  hLu0_fit    : c.L_u0 ≤ c.L_res + 2 * c.L_r
  hLhi_pos    : 1 ≤ c.L_mu_hi
  hLlo_pos    : 1 ≤ c.L_mu_lo
  hwhi_le     : c.w_hi ≤ c.L_mu_hi
  hwlo_le     : c.w_lo ≤ c.L_mu_lo
  hwlo_fit    : c.w_lo + c.L_u0 ≤ c.L_acc
  hLacc_ge    : 2 * max c.L_res c.L_mu_lo ≤ c.L_acc
  hL_sum      : c.L_r + c.L_Z + c.L_res + c.L_mu_hi + c.L_mu_lo + c.L_acc < 2 ^ 19
  hLout_ge    : c.L_Z ≤ c.L_out
  hLout_bound : c.L_out < 2 ^ 18
  hulo0_eq    : c.enable_ulo = 0 → c.L_mu_lo = c.L_mu_hi ∧ c.w_lo = c.w_hi
  hulo1_fit   : c.enable_ulo = 1 → c.w_lo ≤ c.w_hi ∧ (c.w_hi - c.w_lo) + c.L_mu_lo ≤ c.L_mu_hi

theorem Valid.isqrt_valid {c : PrimalCompressCfg} (h : c.Valid) {k_out : Nat}
    (h1 : 1 ≤ k_out) (h2 : k_out ≤ c.k) : (c.isqrtCfg k_out).Valid := by
  have := h.hak_le_n; have := h.hn_bound; have := h.hLr_bound
  exact ⟨h1, by dsimp only [isqrtCfg]; omega, h.hLD_pos, h.hLr_pos, h.hrad_fit, by dsimp only [isqrtCfg]; omega⟩

theorem Valid.floor_valid {c : PrimalCompressCfg} (h : c.Valid) {k_out : Nat}
    (h1 : 1 ≤ k_out) (h2 : k_out ≤ c.k) : (c.floorCfg k_out).Valid := by
  have := h.hak_le_n; have := h.hn_bound; have := h.hLr_bound
  exact ⟨h1, by dsimp only [floorCfg]; omega, h.hLr_pos, by dsimp only [floorCfg]; omega⟩

theorem Valid.scale_valid {c : PrimalCompressCfg} (h : c.Valid) {k_out : Nat}
    (h1 : 1 ≤ k_out) (h2 : k_out ≤ c.k) : (c.scaleCfg k_out).Valid := by
  have := h.hak_le_n; have := h.hn_bound; have := h.hLZ_pos; have := h.hL_sum
  exact ⟨h1, by dsimp only [scaleCfg]; omega, h.hLr_pos, h.hLres_pos,
    by dsimp only [scaleCfg, L_u0]; omega, h.hLu0_fit, by dsimp only [scaleCfg, L_u0]; omega⟩

theorem Valid.cr_valid {c : PrimalCompressCfg} (h : c.Valid) {k_out : Nat}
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

theorem crCfg_scratch_le {c : PrimalCompressCfg} {k_out : Nat} (hle : k_out ≤ c.k) :
    (c.crCfg k_out).scratchWords ≤ (c.crCfg c.k).scratchWords := by
  unfold CompRoundStridedCfg.scratchWords crCfg
  dsimp only [CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_res,
    CompRoundStridedCfg.L_mu_hi, CompRoundStridedCfg.L_mu_lo, CompRoundStridedCfg.L_acc,
    CompRoundStridedCfg.L_u0, CompRoundStridedCfg.L_mul_hi, CompRoundStridedCfg.L_mul_lo,
    CompRoundCfg.L_u0, CompRoundCfg.L_mul_hi, CompRoundCfg.L_mul_lo]
  have := Nat.mul_le_mul_right (max c.L_res c.L_mu_lo) hle
  omega

end PrimalCompressCfg

/-- Memory pointers for `primalCompressJalrCode` (`29`-dword descriptor at `desc_ptr`). -/
structure PrimalCompressMem where
  desc_ptr     : Nat
  D_base       : Nat
  MU_base      : Nat
  tau_ptr      : Nat
  h_ptr        : Nat
  r_buf        : Nat
  rfl_buf      : Nat
  m_buf        : Nat
  d_buf        : Nat
  u_lo_buf     : Nat
  z_buf        : Nat
  yukon_in_ptr : Nat
  work_ptr     : Nat
  deriving DecidableEq, Repr

namespace PrimalCompressMem

abbrev subDescPtr (m : PrimalCompressMem) : Nat := m.work_ptr + 56
abbrev prepSavePtr (m : PrimalCompressMem) : Nat := m.work_ptr + 184
abbrev subScrPtr (m : PrimalCompressMem) : Nat := m.work_ptr + 240

/-- Every byte potentially modified by `primalCompressJalrCode`:
host `D_base`, `MU_base`, `tau_ptr`, `h_ptr`, `desc_ptr` are strictly read-only, AND
`rfl_buf`/`m_buf` (resp. `u_lo_buf`) are completely untouched when `enable_floor = 0`
(resp. `enable_ulo = 0`)! -/
def ModRange (c : PrimalCompressCfg) (m : PrimalCompressMem) (a : Nat) : Prop :=
  InRange a m.r_buf (m.r_buf + 8 * (c.k * c.L_r)) ∨
  (c.enable_floor = 1 ∧ InRange a m.rfl_buf (m.rfl_buf + 8 * (c.k * c.L_r))) ∨
  (c.enable_floor = 1 ∧ InRange a m.m_buf (m.m_buf + 8 * c.L_r)) ∨
  InRange a m.d_buf (m.d_buf + 8 * (c.k * c.L_u0)) ∨
  (c.enable_ulo = 1 ∧ InRange a m.u_lo_buf (m.u_lo_buf + 8 * (c.k * c.k * c.L_mu_lo))) ∨
  InRange a m.z_buf (m.z_buf + 8 * (c.k * c.k * c.L_Z)) ∨
  InRange a m.yukon_in_ptr (m.yukon_in_ptr + 8 * (1 + c.k * c.k * c.L_out)) ∨
  InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)

structure DescMatches (c : PrimalCompressCfg) (m : PrimalCompressMem) (s : State) : Prop where
  hn        : rdW s (m.desc_ptr + 0)   = BitVec.ofNat 64 c.n
  ha        : rdW s (m.desc_ptr + 8)   = BitVec.ofNat 64 c.a
  hk        : rdW s (m.desc_ptr + 16)  = BitVec.ofNat 64 c.k
  htrim     : rdW s (m.desc_ptr + 24)  = BitVec.ofNat 64 c.enable_trim
  hfloor    : rdW s (m.desc_ptr + 32)  = BitVec.ofNat 64 c.enable_floor
  hulo      : rdW s (m.desc_ptr + 40)  = BitVec.ofNat 64 c.enable_ulo
  hLD       : rdW s (m.desc_ptr + 48)  = BitVec.ofNat 64 c.L_D
  hshiftQ   : rdW s (m.desc_ptr + 56)  = BitVec.ofNat 64 c.shiftQ
  hLr       : rdW s (m.desc_ptr + 64)  = BitVec.ofNat 64 c.L_r
  hLZ       : rdW s (m.desc_ptr + 72)  = BitVec.ofNat 64 c.L_Z
  hLres     : rdW s (m.desc_ptr + 80)  = BitVec.ofNat 64 c.L_res
  hLhi      : rdW s (m.desc_ptr + 88)  = BitVec.ofNat 64 c.L_mu_hi
  hwhi      : rdW s (m.desc_ptr + 96)  = BitVec.ofNat 64 c.w_hi
  hLlo      : rdW s (m.desc_ptr + 104) = BitVec.ofNat 64 c.L_mu_lo
  hwlo      : rdW s (m.desc_ptr + 112) = BitVec.ofNat 64 c.w_lo
  hLacc     : rdW s (m.desc_ptr + 120) = BitVec.ofNat 64 c.L_acc
  hLout     : rdW s (m.desc_ptr + 128) = BitVec.ofNat 64 c.L_out
  hD_base   : rdW s (m.desc_ptr + 136) = BitVec.ofNat 64 m.D_base
  hMU_base  : rdW s (m.desc_ptr + 144) = BitVec.ofNat 64 m.MU_base
  htau_ptr  : rdW s (m.desc_ptr + 152) = BitVec.ofNat 64 m.tau_ptr
  hh_ptr    : rdW s (m.desc_ptr + 160) = BitVec.ofNat 64 m.h_ptr
  hr_buf    : rdW s (m.desc_ptr + 168) = BitVec.ofNat 64 m.r_buf
  hrfl_buf  : rdW s (m.desc_ptr + 176) = BitVec.ofNat 64 m.rfl_buf
  hm_buf    : rdW s (m.desc_ptr + 184) = BitVec.ofNat 64 m.m_buf
  hd_buf    : rdW s (m.desc_ptr + 192) = BitVec.ofNat 64 m.d_buf
  hulo_buf  : rdW s (m.desc_ptr + 200) = BitVec.ofNat 64 m.u_lo_buf
  hz_buf    : rdW s (m.desc_ptr + 208) = BitVec.ofNat 64 m.z_buf
  hyukon    : rdW s (m.desc_ptr + 216) = BitVec.ofNat 64 m.yukon_in_ptr
  hwork     : rdW s (m.desc_ptr + 224) = BitVec.ofNat 64 m.work_ptr

/-- Buffer permissions & pairwise non-overlap for `primalCompressJalrCode`. -/
structure Ok (regions : MemoryRegions) (image : Image) (c : PrimalCompressCfg) (m : PrimalCompressMem) : Prop where
  hdesc    : BufOk regions image m.desc_ptr 29 false
  hD       : BufOk regions image m.D_base (c.n * c.L_D) false
  hMU      : BufOk regions image m.MU_base (c.n * c.n * c.L_mu_hi) false
  htau     : c.enable_floor = 1 → BufOk regions image m.tau_ptr c.L_r false
  hh       : BufOk regions image m.h_ptr c.L_r false
  hr       : BufOk regions image m.r_buf (c.k * c.L_r) true
  hrfl     : c.enable_floor = 1 → BufOk regions image m.rfl_buf (c.k * c.L_r) true
  hm       : c.enable_floor = 1 → BufOk regions image m.m_buf c.L_r true
  hd       : BufOk regions image m.d_buf (c.k * c.L_u0) true
  hulo     : c.enable_ulo = 1 → BufOk regions image m.u_lo_buf (c.k * c.k * c.L_mu_lo) true
  hz       : BufOk regions image m.z_buf (c.k * c.k * c.L_Z) true
  hyukon   : BufOk regions image m.yukon_in_ptr (1 + c.k * c.k * c.L_out) true
  hwork    : BufOk regions image m.work_ptr c.workWords true
  hro_desc : ∀ a, InRange a m.desc_ptr (m.desc_ptr + 232) → ¬m.ModRange c a
  hro_D    : ∀ a, InRange a m.D_base (m.D_base + 8 * (c.n * c.L_D)) → ¬m.ModRange c a
  hro_MU   : ∀ a, InRange a m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_mu_hi)) → ¬m.ModRange c a
  hro_tau  : c.enable_floor = 1 → ∀ a, InRange a m.tau_ptr (m.tau_ptr + 8 * c.L_r) → ¬m.ModRange c a
  hro_h    : ∀ a, InRange a m.h_ptr (m.h_ptr + 8 * c.L_r) → ¬m.ModRange c a
  hdisj_r_w    : CompRoundMem.Disj m.r_buf (8 * (c.k * c.L_r)) m.work_ptr (8 * c.workWords)
  hdisj_r_rfl  : c.enable_floor = 1 → CompRoundMem.Disj m.rfl_buf (8 * (c.k * c.L_r)) m.r_buf (8 * (c.k * c.L_r))
  hdisj_r_m    : c.enable_floor = 1 → CompRoundMem.Disj m.m_buf (8 * c.L_r) m.r_buf (8 * (c.k * c.L_r))
  hdisj_rfl_m  : c.enable_floor = 1 → CompRoundMem.Disj m.rfl_buf (8 * (c.k * c.L_r)) m.m_buf (8 * c.L_r)
  hdisj_rfl_w  : c.enable_floor = 1 → CompRoundMem.Disj m.rfl_buf (8 * (c.k * c.L_r)) m.work_ptr (8 * c.workWords)
  hdisj_m_w    : c.enable_floor = 1 → CompRoundMem.Disj m.m_buf (8 * c.L_r) m.work_ptr (8 * c.workWords)
  hdisj_d_r    : CompRoundMem.Disj m.d_buf (8 * (c.k * c.L_u0)) m.r_buf (8 * (c.k * c.L_r))
  hdisj_d_rfl  : c.enable_floor = 1 → CompRoundMem.Disj m.d_buf (8 * (c.k * c.L_u0)) m.rfl_buf (8 * (c.k * c.L_r))
  hdisj_d_m    : c.enable_floor = 1 → CompRoundMem.Disj m.d_buf (8 * (c.k * c.L_u0)) m.m_buf (8 * c.L_r)
  hdisj_d_w    : CompRoundMem.Disj m.d_buf (8 * (c.k * c.L_u0)) m.work_ptr (8 * c.workWords)
  hdisj_ulo_d  : c.enable_ulo = 1 → CompRoundMem.Disj m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_ulo_w  : c.enable_ulo = 1 → CompRoundMem.Disj m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo)) m.work_ptr (8 * c.workWords)
  hdisj_z_d    : CompRoundMem.Disj m.z_buf (8 * (c.k * c.k * c.L_Z)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_z_ulo  : c.enable_ulo = 1 → CompRoundMem.Disj m.z_buf (8 * (c.k * c.k * c.L_Z)) m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo))
  hdisj_z_w    : CompRoundMem.Disj m.z_buf (8 * (c.k * c.k * c.L_Z)) m.work_ptr (8 * c.workWords)
  hdisj_yk_z   : CompRoundMem.Disj m.yukon_in_ptr (8 * (1 + c.k * c.k * c.L_out)) m.z_buf (8 * (c.k * c.k * c.L_Z))
  hdisj_yk_w   : CompRoundMem.Disj m.yukon_in_ptr (8 * (1 + c.k * c.k * c.L_out)) m.work_ptr (8 * c.workWords)

end PrimalCompressMem

def pcOffDriver       : Nat := 0
def pcOffPrefixSelect : Nat := 159
def pcOffDiagIsqrt    : Nat := 230
def pcOffDiagFloorMax : Nat := 378
def pcOffFindExt      : Nat := 474
def pcOffDiagScale    : Nat := 507
def pcOffPrepULo      : Nat := 775
def pcOffCompRound    : Nat := 841
def pcOffFormatYukon  : Nat := 1210

/-- Block 0 (`0..23`, 24 instrs): save `ra, s0..s5` to `work_ptr[0..6]`, compute zero-copy `d_sub` & `mu_sub`. -/
def pmPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (224 : BitVec 12))
  , .base (.SD   .x5  .x1  (0   : BitVec 12))
  , .base (.SD   .x5  .x8  (8   : BitVec 12))
  , .base (.SD   .x5  .x9  (16  : BitVec 12))
  , .base (.SD   .x5  .x18 (24  : BitVec 12))
  , .base (.SD   .x5  .x19 (32  : BitVec 12))
  , .base (.SD   .x5  .x20 (40  : BitVec 12))
  , .base (.SD   .x5  .x21 (48  : BitVec 12))
  , .base (.ADDI .x8  .x10 (0   : BitVec 12))
  , .base (.ADDI .x9  .x5  (0   : BitVec 12))
  , .base (.LD   .x6  .x8  (8   : BitVec 12))
  , .base (.LD   .x7  .x8  (48  : BitVec 12))
  , .base (.MUL  .x5  .x6  .x7)
  , .base (.SLLI .x5  .x5  (3#6))
  , .base (.LD   .x7  .x8  (136 : BitVec 12))
  , .base (.ADD  .x19 .x7  .x5)
  , .base (.LD   .x7  .x8  (0   : BitVec 12))
  , .base (.MUL  .x5  .x6  .x7)
  , .base (.ADD  .x5  .x5  .x6)
  , .base (.LD   .x7  .x8  (88  : BitVec 12))
  , .base (.MUL  .x5  .x5  .x7)
  , .base (.SLLI .x5  .x5  (3#6))
  , .base (.LD   .x7  .x8  (144 : BitVec 12))
  , .base (.ADD  .x20 .x7  .x5)
  ]

/-- Block 1 (`24..31`, 8 instrs): optional `prefixSelectCode` (`enable_trim ∈ {0, 1}`). -/
def pmTrimCode : List Instruction :=
  [ .base (.LD   .x18 .x8  (16  : BitVec 12))
  , .base (.LD   .x5  .x8  (24  : BitVec 12))
  , .base (.BEQ  .x5  .x0  (relBranchOff 26 32))
  , .base (.ADDI .x10 .x19 (0   : BitVec 12))
  , .base (.ADDI .x11 .x18 (0   : BitVec 12))
  , .base (.LD   .x12 .x8  (48  : BitVec 12))
  , .base (.JAL  .x1  (relJalOff 30 pcOffPrefixSelect))
  , .base (.ADDI .x18 .x10 (0   : BitVec 12))
  ]

/-- Block 2 (`32..45`, 14 instrs): populate `DiagIsqrtMem` and call `diagIsqrtCode`. -/
def pmIsqrtCode : List Instruction :=
  [ .base (.SD   .x9  .x18 (56  : BitVec 12))
  , .base (.LD   .x5  .x8  (48  : BitVec 12))
  , .base (.SD   .x9  .x5  (64  : BitVec 12))
  , .base (.LD   .x5  .x8  (56  : BitVec 12))
  , .base (.SD   .x9  .x5  (72  : BitVec 12))
  , .base (.LD   .x5  .x8  (64  : BitVec 12))
  , .base (.SD   .x9  .x5  (80  : BitVec 12))
  , .base (.SD   .x9  .x19 (88  : BitVec 12))
  , .base (.LD   .x5  .x8  (168 : BitVec 12))
  , .base (.SD   .x9  .x5  (96  : BitVec 12))
  , .base (.ADDI .x5  .x9  (240 : BitVec 12))
  , .base (.SD   .x9  .x5  (104 : BitVec 12))
  , .base (.ADDI .x10 .x9  (56  : BitVec 12))
  , .base (.JAL  .x1  (relJalOff 45 pcOffDiagIsqrt))
  ]

/-- Block 3 (`46..72`, 27 instrs): `diagFloorMaxCode` (`enable_floor=1`) vs `dualFindExtremumCode` (`0`). -/
def pmFloorCode : List Instruction :=
  [ .base (.LD   .x5  .x8  (32  : BitVec 12))
  , .base (.BEQ  .x5  .x0  (relBranchOff 47 66))
  , .base (.SD   .x9  .x18 (56  : BitVec 12))
  , .base (.LD   .x5  .x8  (64  : BitVec 12))
  , .base (.SD   .x9  .x5  (64  : BitVec 12))
  , .base (.LD   .x5  .x8  (168 : BitVec 12))
  , .base (.SD   .x9  .x5  (72  : BitVec 12))
  , .base (.LD   .x5  .x8  (152 : BitVec 12))
  , .base (.SD   .x9  .x5  (80  : BitVec 12))
  , .base (.LD   .x5  .x8  (176 : BitVec 12))
  , .base (.SD   .x9  .x5  (88  : BitVec 12))
  , .base (.LD   .x5  .x8  (184 : BitVec 12))
  , .base (.SD   .x9  .x5  (96  : BitVec 12))
  , .base (.ADDI .x5  .x9  (240 : BitVec 12))
  , .base (.SD   .x9  .x5  (104 : BitVec 12))
  , .base (.ADDI .x10 .x9  (56  : BitVec 12))
  , .base (.JAL  .x1  (relJalOff 62 pcOffDiagFloorMax))
  , .base (.LD   .x19 .x8  (176 : BitVec 12))
  , .base (.LD   .x21 .x8  (184 : BitVec 12))
  , .base (.JAL  .x0  (relJalOff 65 73))
  , .base (.LD   .x10 .x8  (168 : BitVec 12))
  , .base (.ADDI .x11 .x18 (0   : BitVec 12))
  , .base (.LD   .x12 .x8  (64  : BitVec 12))
  , .base (.ADDI .x13 .x0  (0   : BitVec 12))
  , .base (.JAL  .x1  (relJalOff 70 pcOffFindExt))
  , .base (.LD   .x19 .x8  (168 : BitVec 12))
  , .base (.ADDI .x21 .x11 (0   : BitVec 12))
  ]

/-- Block 4 (`73..90`, 18 instrs): populate `DiagScaleMem` and call `diagScaleCode`. -/
def pmScaleCode : List Instruction :=
  [ .base (.SD   .x9  .x18 (56  : BitVec 12))
  , .base (.LD   .x5  .x8  (64  : BitVec 12))
  , .base (.SD   .x9  .x5  (64  : BitVec 12))
  , .base (.LD   .x5  .x8  (80  : BitVec 12))
  , .base (.SD   .x9  .x5  (72  : BitVec 12))
  , .base (.LD   .x6  .x8  (72  : BitVec 12))
  , .base (.ADD  .x5  .x6  .x5)
  , .base (.SD   .x9  .x5  (80  : BitVec 12))
  , .base (.SD   .x9  .x19 (88  : BitVec 12))
  , .base (.LD   .x5  .x8  (160 : BitVec 12))
  , .base (.SD   .x9  .x5  (96  : BitVec 12))
  , .base (.SD   .x9  .x21 (104 : BitVec 12))
  , .base (.LD   .x5  .x8  (192 : BitVec 12))
  , .base (.SD   .x9  .x5  (112 : BitVec 12))
  , .base (.ADDI .x5  .x9  (240 : BitVec 12))
  , .base (.SD   .x9  .x5  (120 : BitVec 12))
  , .base (.ADDI .x10 .x9  (56  : BitVec 12))
  , .base (.JAL  .x1  (relJalOff 90 pcOffDiagScale))
  ]

/-- Block 5 (`91..115`, 25 instrs): optional `dualPrepULoStridedCode` (`enable_ulo ∈ {0, 1}`). -/
def pmULoCode : List Instruction :=
  [ .base (.LD   .x5  .x8  (40  : BitVec 12))
  , .base (.BEQ  .x5  .x0  (relBranchOff 92 114))
  , .base (.SD   .x9  .x18 (56  : BitVec 12))
  , .base (.LD   .x5  .x8  (88  : BitVec 12))
  , .base (.SD   .x9  .x5  (64  : BitVec 12))
  , .base (.LD   .x5  .x8  (104 : BitVec 12))
  , .base (.SD   .x9  .x5  (72  : BitVec 12))
  , .base (.LD   .x5  .x8  (96  : BitVec 12))
  , .base (.LD   .x6  .x8  (112 : BitVec 12))
  , .base (.SUB  .x5  .x5  .x6)
  , .base (.SD   .x9  .x5  (80  : BitVec 12))
  , .base (.SD   .x9  .x20 (88  : BitVec 12))
  , .base (.LD   .x5  .x8  (200 : BitVec 12))
  , .base (.SD   .x9  .x5  (96  : BitVec 12))
  , .base (.ADDI .x5  .x9  (184 : BitVec 12))
  , .base (.SD   .x9  .x5  (104 : BitVec 12))
  , .base (.LD   .x5  .x8  (0   : BitVec 12))
  , .base (.SD   .x9  .x5  (112 : BitVec 12))
  , .base (.ADDI .x10 .x9  (56  : BitVec 12))
  , .base (.JAL  .x1  (relJalOff 110 pcOffPrepULo))
  , .base (.LD   .x19 .x8  (200 : BitVec 12))
  , .base (.ADDI .x21 .x18 (0   : BitVec 12))
  , .base (.JAL  .x0  (relJalOff 113 116))
  , .base (.ADDI .x19 .x20 (0   : BitVec 12))
  , .base (.LD   .x21 .x8  (0   : BitVec 12))
  ]

/-- Block 6 (`116..143`, 28 instrs): populate `CompRoundStridedMem` and call `compRoundTriStridedCode`. -/
def pmCompRoundCode : List Instruction :=
  [ .base (.SD   .x9  .x18 (56  : BitVec 12))
  , .base (.LD   .x5  .x8  (72  : BitVec 12))
  , .base (.SD   .x9  .x5  (64  : BitVec 12))
  , .base (.LD   .x5  .x8  (80  : BitVec 12))
  , .base (.SD   .x9  .x5  (72  : BitVec 12))
  , .base (.LD   .x5  .x8  (88  : BitVec 12))
  , .base (.SD   .x9  .x5  (80  : BitVec 12))
  , .base (.LD   .x5  .x8  (96  : BitVec 12))
  , .base (.SD   .x9  .x5  (88  : BitVec 12))
  , .base (.LD   .x5  .x8  (104 : BitVec 12))
  , .base (.SD   .x9  .x5  (96  : BitVec 12))
  , .base (.LD   .x5  .x8  (112 : BitVec 12))
  , .base (.SD   .x9  .x5  (104 : BitVec 12))
  , .base (.LD   .x5  .x8  (120 : BitVec 12))
  , .base (.SD   .x9  .x5  (112 : BitVec 12))
  , .base (.LD   .x5  .x8  (192 : BitVec 12))
  , .base (.SD   .x9  .x5  (120 : BitVec 12))
  , .base (.SD   .x9  .x20 (128 : BitVec 12))
  , .base (.SD   .x9  .x19 (136 : BitVec 12))
  , .base (.LD   .x5  .x8  (208 : BitVec 12))
  , .base (.SD   .x9  .x5  (144 : BitVec 12))
  , .base (.ADDI .x5  .x9  (240 : BitVec 12))
  , .base (.SD   .x9  .x5  (152 : BitVec 12))
  , .base (.LD   .x5  .x8  (0   : BitVec 12))
  , .base (.SD   .x9  .x5  (160 : BitVec 12))
  , .base (.SD   .x9  .x21 (168 : BitVec 12))
  , .base (.ADDI .x10 .x9  (56  : BitVec 12))
  , .base (.JAL  .x1  (relJalOff 143 pcOffCompRound))
  ]

/-- Block 7 (`144..157`, 14 instrs): call `formatYukonInputCode`, set `a0 = k_out`, restore `ra, s0..s5`. -/
def pmYukonEpiCode : List Instruction :=
  [ .base (.LD   .x10 .x8  (216 : BitVec 12))
  , .base (.LD   .x11 .x8  (208 : BitVec 12))
  , .base (.ADDI .x12 .x18 (0   : BitVec 12))
  , .base (.LD   .x13 .x8  (72  : BitVec 12))
  , .base (.LD   .x14 .x8  (128 : BitVec 12))
  , .base (.JAL  .x1  (relJalOff 149 pcOffFormatYukon))
  , .base (.ADDI .x10 .x18 (0   : BitVec 12))
  , .base (.LD   .x1  .x9  (0   : BitVec 12))
  , .base (.LD   .x8  .x9  (8   : BitVec 12))
  , .base (.LD   .x18 .x9  (24  : BitVec 12))
  , .base (.LD   .x19 .x9  (32  : BitVec 12))
  , .base (.LD   .x20 .x9  (40  : BitVec 12))
  , .base (.LD   .x21 .x9  (48  : BitVec 12))
  , .base (.LD   .x9  .x9  (16  : BitVec 12))
  ]

def primalCompressCore : List Instruction :=
  pmPrologueCode ++ pmTrimCode ++ pmIsqrtCode ++ pmFloorCode ++
  pmScaleCode ++ pmULoCode ++ pmCompRoundCode ++ pmYukonEpiCode

def primalCompressJalrCode : List Instruction := jalrWrapCode primalCompressCore

def primalCompressBundleCode : List Instruction :=
  primalCompressJalrCode ++ prefixSelectCode ++ diagIsqrtCode ++ diagFloorMaxCode ++
  dualFindExtremumCode ++ diagScaleCode ++ dualPrepULoStridedCode ++
  compRoundTriStridedCode ++ formatYukonInputCode

theorem primalCompressCore_length : primalCompressCore.length = 158 := by
  unfold primalCompressCore
  simp only [List.length_append]
  decide

theorem primalCompressJalrCode_length : primalCompressJalrCode.length = 159 := by
  rw [primalCompressJalrCode, jalrWrapCode_length, primalCompressCore_length]

theorem primalCompressBundleCode_length : primalCompressBundleCode.length = 1245 := by
  unfold primalCompressBundleCode
  simp only [List.length_append, primalCompressJalrCode_length, prefixSelectCode_length,
    diagIsqrtCode_length, diagFloorMaxCode_length, dualFindExtremumCode_length,
    diagScaleCode_length, dualPrepULoStridedCode_length, compRoundTriStridedCode_length,
    formatYukonInputCode_length]

theorem primalCompressCore_encodable : primalCompressCore.all isEncodable = true := by
  unfold primalCompressCore
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩

theorem primalCompressBundleCode_encodable : primalCompressBundleCode.all isEncodable = true := by
  unfold primalCompressBundleCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨jalrWrapCode_encodable primalCompressCore_encodable, prefixSelectCode_encodable⟩,
    diagIsqrtCode_encodable⟩, diagFloorMaxCode_encodable⟩, dualFindExtremumCode_encodable⟩,
    diagScaleCode_encodable⟩, dualPrepULoStridedCode_encodable⟩,
    compRoundTriStridedCode_encodable⟩, formatYukonInputCode_encodable⟩

theorem primalCompressJalrCode_preservesSp : codePreservesSp primalCompressJalrCode = true :=
  jalrWrapCode_preservesSp (by
    unfold primalCompressCore
    exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
      (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
        (codePreservesSp_append (by decide) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide))

/-- Exact proven RV64IM cycle bound for `primalCompressJalrCode`. -/
def primalCompressJalrCyc (c : PrimalCompressCfg) (k_out : Nat) : Nat :=
  27 +
  (8 + (10 + c.k * (605 + 6 * c.L_D))) +
  (14 + diagIsqrtTotalCyc (c.isqrtCfg k_out)) +
  (20 + max (diagFloorTotalCyc (c.floorCfg k_out)) (findExtremumCyc k_out c.L_r)) +
  (18 + diagScaleTotalCyc (c.scaleCfg k_out)) +
  (23 + prepULoStridedCyc k_out c.L_mu_lo) +
  (28 + crsTotalCyc (c.crCfg k_out)) +
  (15 + formatYukonInputCyc k_out c.L_Z c.L_out)

-- =====================================================================
-- Section 3: Persistent Driver Context & Invariant (`PMCtx`, `PMInv`)
-- =====================================================================

structure PMCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : PrimalCompressCfg) (m : PrimalCompressMem) (s0 : State) : Prop where
  hslice : SliceAt image base primalCompressBundleCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 1245) < 2 ^ 64

theorem PMCtx.sl_drv {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image base primalCompressJalrCode :=
  ctx.hslice.left.left.left.left.left.left.left.left

theorem PMCtx.sl_core {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image base primalCompressCore :=
  jalrWrap_body ctx.sl_drv

theorem PMCtx.sl_sub {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image (base + pcOffPrefixSelect) prefixSelectCode ∧
    SliceAt image (base + pcOffDiagIsqrt) diagIsqrtCode ∧
    SliceAt image (base + pcOffDiagFloorMax) diagFloorMaxCode ∧
    SliceAt image (base + pcOffFindExt) dualFindExtremumCode ∧
    SliceAt image (base + pcOffDiagScale) diagScaleCode ∧
    SliceAt image (base + pcOffPrepULo) dualPrepULoStridedCode ∧
    SliceAt image (base + pcOffCompRound) compRoundTriStridedCode ∧
    SliceAt image (base + pcOffFormatYukon) formatYukonInputCode := by
  have h := ctx.hslice
  have h1 : SliceAt image base (primalCompressJalrCode ++ (prefixSelectCode ++ (diagIsqrtCode ++
      (diagFloorMaxCode ++ (dualFindExtremumCode ++ (diagScaleCode ++
      (dualPrepULoStridedCode ++ (compRoundTriStridedCode ++ formatYukonInputCode)))))))) := by
    unfold primalCompressBundleCode at h; simp only [List.append_assoc] at h; exact h
  have r1 := h1.right; rw [primalCompressJalrCode_length] at r1
  have r2 := r1.right; rw [prefixSelectCode_length, Nat.add_assoc] at r2
  have r3 := r2.right; rw [diagIsqrtCode_length, Nat.add_assoc] at r3
  have r4 := r3.right; rw [diagFloorMaxCode_length, Nat.add_assoc] at r4
  have r5 := r4.right; rw [dualFindExtremumCode_length, Nat.add_assoc] at r5
  have r6 := r5.right; rw [diagScaleCode_length, Nat.add_assoc] at r6
  have r7 := r6.right; rw [dualPrepULoStridedCode_length, Nat.add_assoc] at r7
  have r8 := r7.right; rw [compRoundTriStridedCode_length, Nat.add_assoc] at r8
  exact ⟨r1.left, r2.left, r3.left, r4.left, r5.left, r6.left, r7.left, r8⟩

theorem PMCtx.sl_b0 {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image base pmPrologueCode := ctx.sl_core.left.left.left.left.left.left.left

theorem PMCtx.sl_b1 {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image (base + 24) pmTrimCode := ctx.sl_core.left.left.left.left.left.left.right

theorem PMCtx.sl_b2 {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image (base + 32) pmIsqrtCode := by
  have h := ctx.sl_core.left.left.left.left.left.right; rwa [show (pmPrologueCode ++ pmTrimCode).length = 32 from rfl] at h

theorem PMCtx.sl_b3 {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image (base + 46) pmFloorCode := by
  have h := ctx.sl_core.left.left.left.left.right; rwa [show (pmPrologueCode ++ pmTrimCode ++ pmIsqrtCode).length = 46 from rfl] at h

theorem PMCtx.sl_b4 {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image (base + 73) pmScaleCode := by
  have h := ctx.sl_core.left.left.left.right; rwa [show (pmPrologueCode ++ pmTrimCode ++ pmIsqrtCode ++ pmFloorCode).length = 73 from rfl] at h

theorem PMCtx.sl_b5 {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image (base + 91) pmULoCode := by
  have h := ctx.sl_core.left.left.right; rwa [show (pmPrologueCode ++ pmTrimCode ++ pmIsqrtCode ++ pmFloorCode ++ pmScaleCode).length = 91 from rfl] at h

theorem PMCtx.sl_b6 {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image (base + 116) pmCompRoundCode := by
  have h := ctx.sl_core.left.right; rwa [show (pmPrologueCode ++ pmTrimCode ++ pmIsqrtCode ++ pmFloorCode ++ pmScaleCode ++ pmULoCode).length = 116 from rfl] at h

theorem PMCtx.sl_b7 {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    SliceAt image (base + 144) pmYukonEpiCode := by
  have h := ctx.sl_core.right; rwa [show (pmPrologueCode ++ pmTrimCode ++ pmIsqrtCode ++ pmFloorCode ++ pmScaleCode ++ pmULoCode ++ pmCompRoundCode).length = 144 from rfl] at h

theorem PMCtx.work_sub_ok {regions image base c m s0} (ctx : PMCtx regions image base c m s0) :
    BufOk regions image m.subDescPtr 16 true ∧
    BufOk regions image m.prepSavePtr 7 true ∧
    BufOk regions image m.subScrPtr c.subScratchWords true := by
  have hw := ctx.hm.hwork
  refine ⟨?_, ?_, ?_⟩
  · simpa only [PrimalCompressMem.subDescPtr] using hw.sub (off := 7) (n := 16) (by unfold PrimalCompressCfg.workWords; omega)
  · simpa only [PrimalCompressMem.prepSavePtr] using hw.sub (off := 23) (n := 7) (by unfold PrimalCompressCfg.workWords; omega)
  · simpa only [PrimalCompressMem.subScrPtr] using hw.sub (off := 30) (n := c.subScratchWords) (by unfold PrimalCompressCfg.workWords; omega)

/-- Registers never modified by `primalCompressCore` (`sp` + `s6..s11`). -/
def PMHiSaved (r : Reg) : Prop :=
  IsFullCalleeSaved r ∧ r ≠ .x1 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21

theorem pmHi_ne_temp {r : Reg} (h : PMHiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
  rcases h.1 with rfl | hcs
  · decide
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

structure PMInv (c : PrimalCompressCfg) (m : PrimalCompressMem) (s0 st : State) : Prop where
  hmod   : MemExcept s0 st (m.ModRange c)
  hsv0   : rdW st (m.work_ptr + 0)  = s0.getReg .x1
  hsv1   : rdW st (m.work_ptr + 8)  = s0.getReg .x8
  hsv2   : rdW st (m.work_ptr + 16) = s0.getReg .x9
  hsv3   : rdW st (m.work_ptr + 24) = s0.getReg .x18
  hsv4   : rdW st (m.work_ptr + 32) = s0.getReg .x19
  hsv5   : rdW st (m.work_ptr + 40) = s0.getReg .x20
  hsv6   : rdW st (m.work_ptr + 48) = s0.getReg .x21
  hhi    : ∀ r, PMHiSaved r → st.getReg r = s0.getReg r
  hs0    : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1    : st.getReg .x9  = BitVec.ofNat 64 m.work_ptr
  hs4    : st.getReg .x20 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n c.a)

theorem PMInv.desc_rdW {regions image base c m s0 st}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 st) {i : Nat} (hi : i < 29) :
    rdW st (m.desc_ptr + 8 * i) = rdW s0 (m.desc_ptr + 8 * i) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (ctx.hm.hro_desc _ ⟨by omega, by omega⟩)

theorem PMInv.d_rdW {regions image base c m s0 st}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 st) {w : Nat} (hw : w < c.n * c.L_D) :
    rdW st (m.D_base + 8 * w) = rdW s0 (m.D_base + 8 * w) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hD.lt_pow64; omega) (ctx.hm.hro_D _ ⟨by omega, by omega⟩)

theorem PMInv.mu_rdW {regions image base c m s0 st}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 st) {w : Nat} (hw : w < c.n * c.n * c.L_mu_hi) :
    rdW st (m.MU_base + 8 * w) = rdW s0 (m.MU_base + 8 * w) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hMU.lt_pow64; omega) (ctx.hm.hro_MU _ ⟨by omega, by omega⟩)

theorem PMInv.h_rdW {regions image base c m s0 st}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 st) {w : Nat} (hw : w < c.L_r) :
    rdW st (m.h_ptr + 8 * w) = rdW s0 (m.h_ptr + 8 * w) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hh.lt_pow64; omega) (ctx.hm.hro_h _ ⟨by omega, by omega⟩)

theorem PMInv.tau_rdW {regions image base c m s0 st}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 st)
    (hfl : c.enable_floor = 1) {w : Nat} (hw : w < c.L_r) :
    rdW st (m.tau_ptr + 8 * w) = rdW s0 (m.tau_ptr + 8 * w) :=
  inv.hmod.rdW_eq (by have := (ctx.hm.htau hfl).lt_pow64; omega) (ctx.hm.hro_tau hfl _ ⟨by omega, by omega⟩)

theorem PMInv.preserve {regions image base c m s0 st u} {Q : Nat → Prop}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 st)
    (hmem : MemExcept st u Q)
    (hQ_in : ∀ a, Q a → m.ModRange c a)
    (hQ_sv : ∀ a, InRange a m.work_ptr (m.work_ptr + 56) → ¬Q a)
    (hreg : ∀ r, IsFullCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x21 → u.getReg r = st.getReg r) :
    PMInv c m s0 u := by
  have hwlt : m.work_ptr + 56 ≤ 2 ^ 64 := by
    have := ctx.hm.hwork.lt_pow64; unfold PrimalCompressCfg.workWords at this; omega
  have hsv : ∀ j < 7, rdW u (m.work_ptr + 8 * j) = rdW st (m.work_ptr + 8 * j) := fun j hj =>
    hmem.rdW_eq (by omega) (hQ_sv _ ⟨by omega, by omega⟩)
  exact ⟨inv.hmod.trans (hmem.mono hQ_in),
    (hsv 0 (by decide)).trans inv.hsv0, (hsv 1 (by decide)).trans inv.hsv1,
    (hsv 2 (by decide)).trans inv.hsv2, (hsv 3 (by decide)).trans inv.hsv3,
    (hsv 4 (by decide)).trans inv.hsv4, (hsv 5 (by decide)).trans inv.hsv5,
    (hsv 6 (by decide)).trans inv.hsv6,
    fun r hr => (hreg r hr.1 hr.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.2).trans (inv.hhi r hr),
    (hreg .x8 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.hs0,
    (hreg .x9 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.hs1,
    (hreg .x20 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.hs4⟩

/-- Helper: copy one 64-bit word from `desc_ptr + 8*srcIdx` to `work_ptr + 8*dstIdx` via `x5`. -/
theorem pm_copy_desc_to_sub {regions : MemoryRegions} {image : Image}
    {base k srcIdx dstIdx : Nat} {c : PrimalCompressCfg} {m : PrimalCompressMem}
    {s0 st : State} {code : List Instruction}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 st)
    (hsl : SliceAt image (base + k) code) {off : Nat}
    (hld : fetch image st = some (.base (.LD .x5 .x8 (BitVec.ofNat 12 (8 * srcIdx)))))
    (hsd : ∀ u, u.pc = pcAt (base + k + off + 1) →
      fetch image u = some (.base (.SD .x9 .x5 (BitVec.ofNat 12 (8 * dstIdx)))))
    (hpc : st.pc = pcAt (base + k + off))
    (hsrc : srcIdx < 29) (hdst : 7 ≤ dstIdx) (hdst_lt : dstIdx < 23) :
    ∃ u : State, GuardedRuns regions image st u 2 2 ∧
      u.pc = pcAt (base + k + (off + 2)) ∧
      rdW u (m.work_ptr + 8 * dstIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      u.getReg .x5 = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.work_ptr + 8 * dstIdx → rdW u a = rdW st a) ∧
      (∀ r, r ≠ .x5 → u.getReg r = st.getReg r) ∧
      PMInv c m s0 u := by
  have _ := hsl
  have hwork_lt : dstIdx < c.workWords := by unfold PrimalCompressCfg.workWords; omega
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ :=
    step_ld_word hld hpc ctx.hm.hdesc hsrc (by omega) inv.hs0 (by decide)
  obtain ⟨u, ru, hpu, hwr, hfr, hru⟩ :=
    step_sd_word (hsd t1 hp1) hp1 ctx.hm.hwork hwork_lt (by omega) ((hr1 .x9 (by decide)).trans inv.hs1)
  have hmem : MemExcept st u (fun a => a = m.work_ptr + 8 * dstIdx) := fun a ha hne =>
    (hfr a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1])
  have hinv_u := inv.preserve ctx hmem
    (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by omega)
    (fun r hr _ _ _ _ => (hru r).trans (hr1 r (by
      rcases hr with rfl | hcs
      · decide
      · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))
  exact ⟨u, rt1.thenDo ru, by simpa only [Nat.add_assoc] using hpu,
    hwr.trans (hx5_1.trans (inv.desc_rdW ctx hsrc)),
    (hru .x5).trans (hx5_1.trans (inv.desc_rdW ctx hsrc)),
    fun a ha hne => (hfr a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1]),
    fun r h5 => (hru r).trans (hr1 r h5), hinv_u⟩

-- =====================================================================
-- Section 4: Stages 0–3 (`Prologue`, `PrefixSelect`, `DiagIsqrt`, `DiagFloorMax`)
-- =====================================================================

theorem pm_prologue_spec {regions image base c m s0}
    (ctx : PMCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 24 27 ∧
      s1.pc = pcAt (base + 24) ∧ PMInv c m s0 s1 ∧
      s1.getReg .x19 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D c.a) := by
  have hsl := ctx.sl_b0
  have hwork_ge : 7 ≤ c.workWords := by unfold PrimalCompressCfg.workWords; omega
  have hpc0 : s0.pc = pcAt (base + 0) := by rwa [Nat.add_zero]
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ :=
    step_ld_word (i := 28) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) hx10 (by decide)
  rw [ctx.hdesc.hwork] at hx5_1
  obtain ⟨t2, rt2, hp2, hw0, hf0, hr2⟩ := step_sd_word (i := 0) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 ctx.hm.hwork (by omega) (by decide) hx5_1
  obtain ⟨t3, rt3, hp3, hw1, hf1, hr3⟩ := step_sd_word (i := 1) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hwork (by omega) (by decide) ((hr2 .x5).trans hx5_1)
  obtain ⟨t4, rt4, hp4, hw2, hf2, hr4⟩ := step_sd_word (i := 2) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 ctx.hm.hwork (by omega) (by decide) ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))
  obtain ⟨t5, rt5, hp5, hw3, hf3, hr5⟩ := step_sd_word (i := 3) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 ctx.hm.hwork (by omega) (by decide) ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1)))
  obtain ⟨t6, rt6, hp6, hw4, hf4, hr6⟩ := step_sd_word (i := 4) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 ctx.hm.hwork (by omega) (by decide) ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))))
  obtain ⟨t7, rt7, hp7, hw5, hf5, hr7⟩ := step_sd_word (i := 5) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 ctx.hm.hwork (by omega) (by decide) ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1)))))
  obtain ⟨t8, rt8, hp8, hw6, hf6, hr8⟩ := step_sd_word (i := 6) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 ctx.hm.hwork (by omega) (by decide) ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))))))
  have hr8_s0 : ∀ r, r ≠ .x5 → t8.getReg r = s0.getReg r := fun r h5 =>
    (hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r h5)))))))
  have hx5_8 : t8.getReg .x5 = BitVec.ofNat 64 m.work_ptr :=
    (hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))))))
  have hmod8 : MemExcept s0 t8 (m.ModRange c) := fun a ha hnot => by
    have hnw : ∀ j < 7, a ≠ m.work_ptr + 8 * j := fun j hj heq =>
      hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by unfold PrimalCompressCfg.workWords; omega⟩)))))))
    rw [hf6 a ha (hnw 6 (by decide)), hf5 a ha (hnw 5 (by decide)), hf4 a ha (hnw 4 (by decide)),
        hf3 a ha (hnw 3 (by decide)), hf2 a ha (hnw 2 (by decide)), hf1 a ha (hnw 1 (by decide)),
        hf0 a ha (hnw 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hm1]
  have hwlt : m.work_ptr + 56 ≤ 2 ^ 64 := by have := ctx.hm.hwork.lt_pow64; unfold PrimalCompressCfg.workWords at this; omega
  have hsv8 : rdW t8 (m.work_ptr + 0) = s0.getReg .x1 ∧ rdW t8 (m.work_ptr + 8) = s0.getReg .x8 ∧
      rdW t8 (m.work_ptr + 16) = s0.getReg .x9 ∧ rdW t8 (m.work_ptr + 24) = s0.getReg .x18 ∧
      rdW t8 (m.work_ptr + 32) = s0.getReg .x19 ∧ rdW t8 (m.work_ptr + 40) = s0.getReg .x20 ∧
      rdW t8 (m.work_ptr + 48) = s0.getReg .x21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega),
          show m.work_ptr + 0 = m.work_ptr + 8 * 0 by omega, hw0, hr1 .x1 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega),
          show m.work_ptr + 8 = m.work_ptr + 8 * 1 by omega, hw1, hr2 .x8, hr1 .x8 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hf3 _ (by omega) (by omega), show m.work_ptr + 16 = m.work_ptr + 8 * 2 by omega, hw2, hr3 .x9, hr2 .x9, hr1 .x9 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          show m.work_ptr + 24 = m.work_ptr + 8 * 3 by omega, hw3, hr4 .x18, hr3 .x18, hr2 .x18, hr1 .x18 (by decide)]
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega),
          show m.work_ptr + 32 = m.work_ptr + 8 * 4 by omega, hw4, hr5 .x19, hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19 (by decide)]
    · rw [hf6 _ (by omega) (by omega), show m.work_ptr + 40 = m.work_ptr + 8 * 5 by omega, hw5, hr6 .x20, hr5 .x20, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20 (by decide)]
    · rw [show m.work_ptr + 48 = m.work_ptr + 8 * 6 by omega, hw6, hr7 .x21, hr6 .x21, hr5 .x21, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21 (by decide)]
  obtain ⟨t9, rt9, hp9, hm9, hx8_9, hr9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, rt10, hp10, hm10, hx9_10, hr10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 (by decide)
  have hx8_10 : t10.getReg .x8 = BitVec.ofNat 64 m.desc_ptr :=
    (hr10 .x8 (by decide)).trans (hx8_9.trans ((hr8_s0 .x10 (by decide)).trans hx10))
  have hx9_10' : t10.getReg .x9 = BitVec.ofNat 64 m.work_ptr := hx9_10.trans ((hr9 .x5 (by decide)).trans hx5_8)
  have hdesc8 : ∀ i < 29, rdW t8 (m.desc_ptr + 8 * i) = rdW s0 (m.desc_ptr + 8 * i) := fun i hi =>
    hmod8.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (ctx.hm.hro_desc _ ⟨by omega, by omega⟩)
  obtain ⟨t11, rt11, hp11, hm11, hx6_11, hr11⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 10) (by decide) hp10) hp10 ctx.hm.hdesc (by decide) (by decide) hx8_10 (by decide)
  obtain ⟨t12, rt12, hp12, hm12, hx7_12, hr12⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 11) (by decide) hp11) hp11 ctx.hm.hdesc (by decide) (by decide) ((hr11 .x8 (by decide)).trans hx8_10) (by decide)
  obtain ⟨t13, rt13, hp13, hm13, hx5_13, hr13⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp12) hp12 (by decide)
  obtain ⟨t14, rt14, hp14, hm14, hx5_14, hr14⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp13) hp13 (by decide)
  obtain ⟨t15, rt15, hp15, hm15, hx7_15, hr15⟩ := step_ld_word (i := 17) (fetch_of_slice hsl (k := 14) (by decide) hp14) hp14 ctx.hm.hdesc (by decide) (by decide) ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans hx8_10)))) (by decide)
  obtain ⟨t16, rt16, hp16, hm16, hx19_16, hr16⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hp15) hp15 (by decide)
  obtain ⟨t17, rt17, hp17, hm17, hx7_17, hr17⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 16) (by decide) hp16) hp16 ctx.hm.hdesc (by decide) (by decide) ((hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans hx8_10)))))) (by decide)
  obtain ⟨t18, rt18, hp18, hm18, hx5_18, hr18⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hp17) hp17 (by decide)
  obtain ⟨t19, rt19, hp19, hm19, hx5_19, hr19⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp18) hp18 (by decide)
  obtain ⟨t20, rt20, hp20, hm20, hx7_20, hr20⟩ := step_ld_word (i := 11) (fetch_of_slice hsl (k := 19) (by decide) hp19) hp19 ctx.hm.hdesc (by decide) (by decide) ((hr19 .x8 (by decide)).trans ((hr18 .x8 (by decide)).trans ((hr17 .x8 (by decide)).trans ((hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans hx8_10))))))))) (by decide)
  obtain ⟨t21, rt21, hp21, hm21, hx5_21, hr21⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp20) hp20 (by decide)
  obtain ⟨t22, rt22, hp22, hm22, hx5_22, hr22⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hp21) hp21 (by decide)
  obtain ⟨t23, rt23, hp23, hm23, hx7_23, hr23⟩ := step_ld_word (i := 18) (fetch_of_slice hsl (k := 22) (by decide) hp22) hp22 ctx.hm.hdesc (by decide) (by decide) ((hr22 .x8 (by decide)).trans ((hr21 .x8 (by decide)).trans ((hr20 .x8 (by decide)).trans ((hr19 .x8 (by decide)).trans ((hr18 .x8 (by decide)).trans ((hr17 .x8 (by decide)).trans ((hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans hx8_10)))))))))))) (by decide)
  obtain ⟨t24, rt24, hp24, hm24, hx20_24, hr24⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hp23) hp23 (by decide)
  have hm_24_8 : t24.mem = t8.mem := hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9))))))))))))))
  have ha_b : c.a ≤ 2048 := by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega
  have hLD_b := ctx.hc.hLD_bound; have hn_b := ctx.hc.hn_bound; have hLhi_b : c.L_mu_hi < 2 ^ 19 := by have := ctx.hc.hL_sum; omega
  have haLD : c.a * c.L_D < 2 ^ 61 := by have : c.a * c.L_D ≤ 2048 * 2048 := Nat.mul_le_mul ha_b hLD_b; omega
  have hmu_idx : (c.a * c.n + c.a) * c.L_mu_hi < 2 ^ 61 := by
    have h1 : c.a * c.n ≤ 2048 * 2048 := Nat.mul_le_mul ha_b hn_b
    have h2 : (c.a * c.n + c.a) * c.L_mu_hi ≤ (2048 * 2048 + 2048) * 2 ^ 19 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hx6_val : t11.getReg .x6 = BitVec.ofNat 64 c.a := by
    rw [hx6_11, show rdW t10 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm10, hm9], hdesc8 1 (by decide)]; exact ctx.hdesc.ha
  have hx19_24 : t24.getReg .x19 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D c.a) := by
    rw [hr24 .x19 (by decide), hr23 .x19 (by decide), hr22 .x19 (by decide), hr21 .x19 (by decide),
        hr20 .x19 (by decide), hr19 .x19 (by decide), hr18 .x19 (by decide), hr17 .x19 (by decide),
        hx19_16, hx7_15, hr15 .x5 (by decide), hx5_14, hx5_13, hr12 .x6 (by decide), hx6_val, hx7_12,
        show rdW t14 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm14, hm13, hm12, hm11, hm10, hm9],
        show rdW t11 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm11, hm10, hm9],
        hdesc8 17 (by decide), hdesc8 6 (by decide), ctx.hdesc.hD_base, ctx.hdesc.hLD,
        pm_mul_bv, pm_slli3 haLD, bv64_add]
  have hx20_24' : t24.getReg .x20 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_mu_hi c.n c.a) := by
    have hx6_18 : t18.getReg .x6 = BitVec.ofNat 64 c.a :=
      (hr18 .x6 (by decide)).trans ((hr17 .x6 (by decide)).trans ((hr16 .x6 (by decide)).trans ((hr15 .x6 (by decide)).trans
        ((hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans ((hr12 .x6 (by decide)).trans hx6_val))))))
    have hx6_17 : t17.getReg .x6 = BitVec.ofNat 64 c.a :=
      (hr17 .x6 (by decide)).trans ((hr16 .x6 (by decide)).trans ((hr15 .x6 (by decide)).trans
        ((hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans ((hr12 .x6 (by decide)).trans hx6_val)))))
    rw [hx20_24, hx7_23, hr23 .x5 (by decide), hx5_22, hx5_21, hr20 .x5 (by decide), hx5_19, hx5_18, hx6_18, hx6_17,
        hx7_17, hx7_20,
        show rdW t22 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm22, hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9],
        show rdW t19 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9],
        show rdW t16 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9],
        hdesc8 18 (by decide), hdesc8 11 (by decide), hdesc8 0 (by decide),
        ctx.hdesc.hMU_base, ctx.hdesc.hLhi, ctx.hdesc.hn,
        pm_mul_bv, bv64_add, pm_mul_bv, pm_slli3 hmu_idx, bv64_add]
  have r1_12 := ((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12
  have r13_24 := ((((((((((rt13.thenDo rt14).thenDo rt15).thenDo rt16).thenDo rt17).thenDo rt18).thenDo rt19).thenDo rt20).thenDo rt21).thenDo rt22).thenDo rt23).thenDo rt24
  have hkeep_24 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → r ≠ .x19 → r ≠ .x20 →
      t24.getReg r = t8.getReg r := fun r h5 h6 h7 h8 h9 h19 h20 =>
    (hr24 r h20).trans ((hr23 r h7).trans ((hr22 r h5).trans ((hr21 r h5).trans ((hr20 r h7).trans
      ((hr19 r h5).trans ((hr18 r h5).trans ((hr17 r h7).trans ((hr16 r h19).trans ((hr15 r h7).trans
        ((hr14 r h5).trans ((hr13 r h5).trans ((hr12 r h7).trans ((hr11 r h6).trans ((hr10 r h9).trans (hr9 r h8)))))))))))))))
  refine ⟨t24, (GuardedRunsLe.of_exact (r1_12.thenDo r13_24)).mono (by omega) (by omega),
    by simpa only [Nat.add_assoc] using hp24, ?_, hx19_24⟩
  refine ⟨hmod8.trans (MemExcept.of_mem_eq hm_24_8 _),
    (by unfold rdW MachineState.getMem; rw [hm_24_8] : rdW t24 _ = rdW t8 _).trans hsv8.1,
    (by unfold rdW MachineState.getMem; rw [hm_24_8] : rdW t24 _ = rdW t8 _).trans hsv8.2.1,
    (by unfold rdW MachineState.getMem; rw [hm_24_8] : rdW t24 _ = rdW t8 _).trans hsv8.2.2.1,
    (by unfold rdW MachineState.getMem; rw [hm_24_8] : rdW t24 _ = rdW t8 _).trans hsv8.2.2.2.1,
    (by unfold rdW MachineState.getMem; rw [hm_24_8] : rdW t24 _ = rdW t8 _).trans hsv8.2.2.2.2.1,
    (by unfold rdW MachineState.getMem; rw [hm_24_8] : rdW t24 _ = rdW t8 _).trans hsv8.2.2.2.2.2.1,
    (by unfold rdW MachineState.getMem; rw [hm_24_8] : rdW t24 _ = rdW t8 _).trans hsv8.2.2.2.2.2.2,
    fun r hr => by
      have ht := pmHi_ne_temp hr
      exact (hkeep_24 r ht.1 ht.2.1 ht.2.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1).trans (hr8_s0 r ht.1),
    (hr24 .x8 (by decide)).trans ((hr23 .x8 (by decide)).trans ((hr22 .x8 (by decide)).trans ((hr21 .x8 (by decide)).trans
      ((hr20 .x8 (by decide)).trans ((hr19 .x8 (by decide)).trans ((hr18 .x8 (by decide)).trans ((hr17 .x8 (by decide)).trans
        ((hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans
          ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans hx8_10))))))))))))),
    (hr24 .x9 (by decide)).trans ((hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans ((hr21 .x9 (by decide)).trans
      ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans
        ((hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans
          ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans hx9_10'))))))))))))),
    hx20_24'⟩

private theorem prefixSelectLoop_congr {f g : Nat → Nat} :
    ∀ len, (∀ i < len, f i = g i) → (len = 0 → f 0 = g 0) →
      prefixSelectLoop f len = prefixSelectLoop g len
  | 0, _, h0 => by simp only [prefixSelectLoop, h0 rfl]
  | 1, h, _ => by simp only [prefixSelectLoop, h 0 (by omega)]
  | j' + 2, h, _ => by
    have hstep : ∀ u : Nat → Nat, prefixSelectLoop u (j' + 2) =
        let prev := prefixSelectLoop u (j' + 1)
        let cs := prev.2.2 + u (j' + 1)
        if cs * prev.1 < prev.2.1 * (j' + 2) then (j' + 2, cs, cs)
        else (prev.1, prev.2.1, cs) := fun _ => rfl
    rw [hstep f, hstep g,
      prefixSelectLoop_congr (j' + 1) (fun i hi => h i (by omega)) (fun h' => by omega),
      h (j' + 1) (by omega)]

theorem pm_stage1_trim_spec {regions image base c m s0 s1}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s1)
    (hpc : s1.pc = pcAt (base + 24))
    (hs3 : s1.getReg .x19 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D c.a))
    (hDpos : c.enable_trim = 1 → ∀ i < c.k, 0 < getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) :
    let logs := fun i => intLog2BinSq (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24
    let k_out := primalWindowRank c.k (prefixSelectRef logs c.k) c.enable_trim
    ∃ s2 : State, GuardedRunsLe regions image s1 s2 (18 + c.k * (555 + 6 * c.L_D)) (18 + c.k * (605 + 6 * c.L_D)) ∧
      s2.pc = pcAt (base + 32) ∧ s2.mem = s1.mem ∧ PMInv c m s0 s2 ∧
      1 ≤ k_out ∧ k_out ≤ c.k ∧
      s2.getReg .x18 = BitVec.ofNat 64 k_out ∧
      s2.getReg .x19 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D c.a) ∧
      (c.enable_trim = 1 → ∀ j, 1 ≤ j → j ≤ c.k → prefixLogSum logs k_out * j ≤ prefixLogSum logs j * k_out) := by
  dsimp only
  have hsl := ctx.sl_b1; have hpc0 : s1.pc = pcAt (base + 24 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hm1, hx18_1, hr1⟩ :=
    step_ld_word (i := 2) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ :=
    step_ld_word (i := 3) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 ctx.hm.hdesc (by decide) (by decide) ((hr1 .x8 (by decide)).trans inv.hs0) (by decide)
  have hx18_v : t2.getReg .x18 = BitVec.ofNat 64 c.k := by
    rw [hr2 .x18 (by decide), hx18_1, inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.hk
  have hx5_v : t2.getReg .x5 = BitVec.ofNat 64 c.enable_trim := by
    rw [hx5_2, show rdW t1 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm1], inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.htrim
  have hm2_1 : t2.mem = s1.mem := hm2.trans hm1
  rcases ctx.hc.htrim_flag with h0 | h1
  · simp only [primalWindowRank, h0, ↓reduceIte, show (0 : Nat) ≠ 1 by decide, IsEmpty.forall_iff, and_true]
    obtain ⟨t3, rt3, hp3, hm3, hr3⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2
        (by rw [hx5_v, h0, getReg_x0]) (pm_pcAt_br base (by omega) (by decide) (by decide))
    have hm3_1 : t3.mem = s1.mem := hm3.trans hm2_1
    have hinv3 := inv.preserve ctx (MemExcept.of_mem_eq hm3_1 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr _ h18 _ _ => (hr3 r).trans ((hr2 r (fullCalleeSaved_ne_temp hr).1).trans (hr1 r h18)))
    exact ⟨t3, (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3)).mono (by omega) (by omega),
      hp3, hm3_1, hinv3, ctx.hc.hk_pos, le_rfl, (hr3 .x18).trans hx18_v,
      (hr3 .x19).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hs3))⟩
  · simp only [primalWindowRank, h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    obtain ⟨t3, rt3, hp3, hm3, hr3⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2
        (by rw [hx5_v, h1, getReg_x0]; decide)
    obtain ⟨t4, rt4, hp4, hm4, hx10_4, hr4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
    obtain ⟨t5, rt5, hp5, hm5, hx11_5, hr5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (by decide)
    have hx8_t5 : t5.getReg .x8 = BitVec.ofNat 64 m.desc_ptr :=
      (hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0))))
    obtain ⟨t6, rt6, hp6, hm6, hx12_6, hr6⟩ :=
      step_ld_word (i := 6) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 ctx.hm.hdesc (by decide) (by decide) hx8_t5 (by decide)
    obtain ⟨t7, rt7, hp7, hm7, hx1_7, hr7⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6
        (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    have hm7_1 : t7.mem = s1.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2_1))))
    have hD_t7 : ∀ i < c.k, getU t7 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D =
        getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D := fun i hi =>
      getU_congr fun w hw => by
        rw [show rdW t7 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm7_1],
            dSub_entry_eq, show m.D_base + 8 * ((c.a + i) * c.L_D) + 8 * w = m.D_base + 8 * ((c.a + i) * c.L_D + w) by omega]
        have hlt : (c.a + i) * c.L_D + w < c.n * c.L_D := by
          have := Nat.mul_le_mul_right c.L_D (show c.a + i + 1 ≤ c.n by have := ctx.hc.hak_le_n; omega)
          rw [Nat.succ_mul] at this; omega
        exact inv.d_rdW ctx hlt
    have hsl_ps := ctx.sl_sub.1
    have hD_sub : BufOk regions (maskImage image (base + pcOffPrefixSelect) prefixSelectCode.length)
        (dSubPtr m.D_base c.L_D c.a) (c.k * c.L_D) false := dSub_buf ctx.hm.hD ctx.hc.hak_le_n
    obtain ⟨u1, ru1_m, hpu1, hmu1, hcs_u1, hx10_u1, hk1, hkt, hmin_u1⟩ :=
      prefixSelect_spec (ret := base + 31) (sliceAt_maskImage hsl_ps) hD_sub
        ctx.hc.hk_pos (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega)
        ctx.hc.hLD_pos ctx.hc.hLD_bound (fun i hi => by rw [hD_t7 i hi]; exact hDpos h1 i hi)
        (pm_base_lt ctx.hbase (by decide)) hp7 (by rw [hx1_7])
        ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans (hx10_4.trans ((hr3 .x19).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hs3)))))))
        ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans (hx11_5.trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans hx18_v)))))
        ((hr7 .x12 (by decide)).trans (hx12_6.trans ((by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2_1] : rdW t5 _ = rdW s1 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLD))))
    obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_ps prefixSelectCode_preservesSp ru1_m hcs_u1
    have hpc_u1' : u1.pc = pcAt (base + 24 + 7) := by rw [hpu1]
    obtain ⟨s2, rs2, hps2, hms2, hx18_s2, hrs2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hpc_u1') hpc_u1' (by decide)
    have hpref_eq : prefixSelectRef (fun i => intLog2BinSq (getU t7 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24) c.k =
        prefixSelectRef (fun i => intLog2BinSq (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24) c.k :=
      congrArg Prod.fst (prefixSelectLoop_congr c.k
        (fun i hi => congrArg (fun v => intLog2BinSq v 24) (hD_t7 i hi))
        (fun hk0 => absurd hk0 (by have := ctx.hc.hk_pos; omega)))
    have hsum_eq : ∀ j ≤ c.k, prefixLogSum (fun i => intLog2BinSq (getU t7 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24) j =
        prefixLogSum (fun i => intLog2BinSq (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D) 24) j := by
      intro j hj; unfold prefixLogSum; refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only; rw [hD_t7 i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)]
    have hm_s2 : s2.mem = s1.mem := hms2.trans (hmu1.trans hm7_1)
    have hinv_s2 := inv.preserve ctx (MemExcept.of_mem_eq hm_s2 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr h1' h18 _ _ => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
          rcases hr with rfl | hcs; · decide
          · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrs2 r h18).trans ((hfull_u1 r hr).trans ((hr7 r h1').trans ((hr6 r hne.2.2.2).trans
          ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r).trans ((hr2 r hne.1).trans (hr1 r h18)))))))))
    have r_pre := (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
    have hrun := ((GuardedRunsLe.of_exact r_pre).thenDo ru1).thenDo (GuardedRunsLe.of_exact rs2)
    refine ⟨s2, hrun.mono (by omega) (by omega), by simpa only [Nat.add_assoc] using hps2, hm_s2, hinv_s2,
      hpref_eq ▸ hk1, hpref_eq ▸ hkt, hx18_s2.trans (hx10_u1.trans (congrArg (BitVec.ofNat 64) hpref_eq)),
      (hrs2 .x19 (by decide)).trans ((hfull_u1 .x19 (Or.inr (by decide))).trans ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hs3)))))))),
      fun _ j hj1 hjt => ?_⟩
    have hm' := hmin_u1 j hj1 hjt
    rw [hpref_eq, hsum_eq _ (hpref_eq ▸ hkt), hsum_eq _ hjt] at hm'
    exact hm'

theorem pm_stage2_isqrt_spec {regions image base c m s0 s2 k_out}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s2)
    (hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k)
    (hpc : s2.pc = pcAt (base + 32))
    (hs2 : s2.getReg .x18 = BitVec.ofNat 64 k_out)
    (hs3 : s2.getReg .x19 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D c.a)) :
    ∃ s3 : State, GuardedRunsLe regions image s2 s3 (14 + diagIsqrtTotalCyc (c.isqrtCfg k_out)) (14 + diagIsqrtTotalCyc (c.isqrtCfg k_out)) ∧
      s3.pc = pcAt (base + 46) ∧ PMInv c m s0 s3 ∧
      s3.getReg .x18 = BitVec.ofNat 64 k_out ∧
      ∀ i < k_out, getU s3 (m.r_buf + 8 * (i * c.L_r)) c.L_r =
        Nat.sqrt (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * (i * c.L_D)) c.L_D * 2 ^ (64 * c.shiftQ)) := by
  have hsl := ctx.sl_b2; have hw_lt : 15 ≤ c.workWords := by unfold PrimalCompressCfg.workWords; omega
  have hpc0 : s2.pc = pcAt (base + 32 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hw1, hf1, hr1⟩ := step_sd_word (i := 7) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hwork (by omega) (by decide) inv.hs1
  have hinv1 := inv.preserve ctx (fun a ha hne => hf1 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr1 r)
  obtain ⟨t2, rt2, hp2, hw2, _, hf2, hr2, hinv2⟩ := pm_copy_desc_to_sub ctx hinv1 hsl (off := 1) (srcIdx := 6) (dstIdx := 8) (fetch_of_slice hsl (k := 1) (by decide) hp1) (fun u hu => fetch_of_slice hsl (k := 2) (by decide) hu) hp1 (by decide) (by decide) (by decide)
  obtain ⟨t3, rt3, hp3, hw3, _, hf3, hr3, hinv3⟩ := pm_copy_desc_to_sub ctx hinv2 hsl (off := 3) (srcIdx := 7) (dstIdx := 9) (fetch_of_slice hsl (k := 3) (by decide) hp2) (fun u hu => fetch_of_slice hsl (k := 4) (by decide) hu) hp2 (by decide) (by decide) (by decide)
  obtain ⟨t4, rt4, hp4, hw4, _, hf4, hr4, hinv4⟩ := pm_copy_desc_to_sub ctx hinv3 hsl (off := 5) (srcIdx := 8) (dstIdx := 10) (fetch_of_slice hsl (k := 5) (by decide) hp3) (fun u hu => fetch_of_slice hsl (k := 6) (by decide) hu) hp3 (by decide) (by decide) (by decide)
  obtain ⟨t5, rt5, hp5, hw5, hf5, hr5⟩ := step_sd_word (i := 11) (fetch_of_slice hsl (k := 7) (by decide) hp4) hp4 ctx.hm.hwork (by omega) (by decide) hinv4.hs1
  have hinv5 := hinv4.preserve ctx (fun a ha hne => hf5 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr5 r)
  obtain ⟨t6, rt6, hp6, hw6, _, hf6, hr6, hinv6⟩ := pm_copy_desc_to_sub ctx hinv5 hsl (off := 8) (srcIdx := 21) (dstIdx := 12) (fetch_of_slice hsl (k := 8) (by decide) hp5) (fun u hu => fetch_of_slice hsl (k := 9) (by decide) hu) hp5 (by decide) (by decide) (by decide)
  obtain ⟨t7, rt7, hp7, hm7, hx5_7, hr7⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp6) hp6 (by decide)
  obtain ⟨t8, rt8, hp8, hw8, hf8, hr8⟩ := step_sd_word (i := 13) (fetch_of_slice hsl (k := 11) (by decide) hp7) hp7 ctx.hm.hwork (by omega) (by decide) ((hr7 .x9 (by decide)).trans hinv6.hs1)
  obtain ⟨t9, rt9, hp9, hm9, hx10_9, hr9⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, rt10, hp10, hm10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp9) hp9 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv10 := hinv6.preserve ctx (fun a ha hne => by
      rw [show rdW t10 a = rdW t8 a by unfold rdW MachineState.getMem; rw [hm10, hm9], hf8 a ha hne]
      unfold rdW MachineState.getMem; rw [hm7])
    (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by omega)
    (fun r hr h1 _ _ _ => (hr10 r h1).trans ((hr9 r (fullCalleeSaved_ne_temp hr).2.2.2.1).trans ((hr8 r).trans (hr7 r (fullCalleeSaved_ne_temp hr).1))))
  let ci := c.isqrtCfg k_out
  let mi : DiagIsqrtMem := { desc_ptr := m.subDescPtr, d_in_ptr := dSubPtr m.D_base c.L_D c.a, r_out_ptr := m.r_buf, scratch_ptr := m.subScrPtr }
  have hmi_ok : mi.Ok regions (maskImage image (base + pcOffDiagIsqrt) diagIsqrtCode.length) ci := by
    have ⟨hsd, _, hscr⟩ := ctx.work_sub_ok
    have hscr_le : ci.scratchWords ≤ c.subScratchWords := le_max_left _ _
    have hkr_le : k_out * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hkt
    have hkd_le : (c.a + k_out) * c.L_D ≤ c.n * c.L_D := Nat.mul_le_mul_right c.L_D (by have := ctx.hc.hak_le_n; omega)
    have hkr_pos : 0 < k_out * c.L_r := Nat.mul_pos (by omega) ctx.hc.hLr_pos
    have hkd_pos : 0 < k_out * c.L_D := Nat.mul_pos (by omega) ctx.hc.hLD_pos
    have hscr_pos : 0 < ci.scratchWords := by unfold DiagIsqrtCfg.scratchWords; omega
    refine ⟨hsd.toRead.sub (off := 0) (n := 7) (by decide), dSub_prefix_buf ctx.hm.hD ctx.hc.hak_le_n hkt,
      ctx.hm.hr.sub (off := 0) (by dsimp only [ci, PrimalCompressCfg.isqrtCfg]; omega),
      hscr.sub (off := 0) (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ci, mi, PrimalCompressCfg.isqrtCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h
      unfold dSubPtr at h
      have h1 : InRange (max m.r_buf (dSubPtr m.D_base c.L_D c.a)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by
        unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_le; omega
      exact ctx.hm.hro_D _ h1 (Or.inl ⟨by unfold dSubPtr; omega, by unfold dSubPtr; omega⟩)
    · dsimp only [ci, mi, PrimalCompressCfg.isqrtCfg]
      rcases ctx.hm.hdisj_r_w with h | h <;> [left; right] <;> unfold PrimalCompressMem.subDescPtr PrimalCompressCfg.workWords at * <;> omega
    · dsimp only [mi]
      rcases ctx.hm.hdisj_r_w with h | h <;> [left; right] <;> unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at * <;> (dsimp only [ci, PrimalCompressCfg.isqrtCfg] at hscr_le ⊢; omega)
    · dsimp only [mi]; unfold CompRoundMem.Disj; by_contra h; push Not at h
      unfold dSubPtr at h
      have h1 : InRange (max m.subScrPtr (dSubPtr m.D_base c.L_D c.a)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by
        unfold dSubPtr InRange; dsimp only [ci, PrimalCompressCfg.isqrtCfg] at h hscr_le hscr_pos; rw [Nat.add_mul] at hkd_le; omega
      exact ctx.hm.hro_D _ h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold PrimalCompressMem.subScrPtr at h ⊢; unfold dSubPtr; omega, by unfold PrimalCompressMem.subScrPtr at h ⊢; unfold dSubPtr PrimalCompressCfg.workWords; omega⟩)))))))
    · right; dsimp only [ci, mi]; unfold PrimalCompressMem.subDescPtr PrimalCompressMem.subScrPtr; omega
  have hlt64 := ctx.hm.hwork.lt_pow64
  have hmi_desc : mi.DescMatches ci t10 := by
    have hmeq : ∀ a, rdW t10 a = rdW t8 a := fun a => by unfold rdW MachineState.getMem; rw [hm10, hm9]
    have hmeq7 : ∀ a, rdW t7 a = rdW t6 a := fun a => by unfold rdW MachineState.getMem; rw [hm7]
    unfold DiagIsqrtMem.DescMatches; dsimp only [ci, mi, PrimalCompressCfg.isqrtCfg, PrimalCompressMem.subDescPtr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmeq, hf8 _ (by omega) (by omega), hmeq7, hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.work_ptr + 56 + 0 = m.work_ptr + 8 * 7 by omega, hw1, hs2]
    · rw [hmeq, hf8 _ (by omega) (by omega), hmeq7, hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.work_ptr + 56 + 8 = m.work_ptr + 8 * 8 by omega, hw2]; exact ctx.hdesc.hLD
    · rw [hmeq, hf8 _ (by omega) (by omega), hmeq7, hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.work_ptr + 56 + 16 = m.work_ptr + 8 * 9 by omega, hw3]; exact ctx.hdesc.hshiftQ
    · rw [hmeq, hf8 _ (by omega) (by omega), hmeq7, hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show m.work_ptr + 56 + 24 = m.work_ptr + 8 * 10 by omega, hw4]; exact ctx.hdesc.hLr
    · rw [hmeq, hf8 _ (by omega) (by omega), hmeq7, hf6 _ (by omega) (by omega), show m.work_ptr + 56 + 32 = m.work_ptr + 8 * 11 by omega, hw5, hr4 .x19 (by decide), hr3 .x19 (by decide), hr2 .x19 (by decide), hr1 .x19, hs3]
    · rw [hmeq, hf8 _ (by omega) (by omega), hmeq7, show m.work_ptr + 56 + 40 = m.work_ptr + 8 * 12 by omega, hw6]; exact ctx.hdesc.hr_buf
    · rw [hmeq, show m.work_ptr + 56 + 48 = m.work_ptr + 8 * 13 by omega, hw8, hx5_7, hinv6.hs1, pm_sext12_240, bv64_add]
  have hsl_di := ctx.sl_sub.2.1
  obtain ⟨s3, rs3_m, hps3, hcs3, hmod3, hr_out⟩ :=
    diagIsqrt_spec (ret := base + 46) (sliceAt_maskImage hsl_di) (ctx.hc.isqrt_valid hk1 hkt) hmi_ok hmi_desc
      (by rw [diagIsqrtCode_length]; exact pm_base_add_lt ctx.hbase (by unfold pcOffDiagIsqrt; decide))
      (pm_base_lt ctx.hbase (by decide)) hp10 (by rw [hx1_10])
      (by rw [hr10 .x10 (by decide), hx10_9, hr8 .x9, hr7 .x9 (by decide), hinv6.hs1, pm_sext12_56, bv64_add])
  obtain ⟨rs3, hfull3⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_di diagIsqrtCode_preservesSp rs3_m hcs3
  have hinv_s3 := hinv10.preserve ctx hmod3
    (fun a ha => by
      unfold DiagIsqrtMem.ModRange at ha; dsimp only [mi] at ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; dsimp only [PrimalCompressCfg.isqrtCfg] at h2; have := Nat.mul_le_mul_right c.L_r hkt; exact ⟨h1, by omega⟩
      · right; right; right; right; right; right; right
        have : (c.isqrtCfg k_out).scratchWords ≤ c.subScratchWords := le_max_left _ _
        unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1, h2⟩ ha => by
      unfold DiagIsqrtMem.ModRange at ha; dsimp only [ci, mi, PrimalCompressCfg.isqrtCfg] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have := Nat.mul_le_mul_right c.L_r hkt
        rcases ctx.hm.hdisj_r_w with hd | hd <;> unfold PrimalCompressCfg.workWords at * <;> omega
      · unfold PrimalCompressMem.subScrPtr at h3; omega)
    (fun r hr _ _ _ _ => hfull3 r hr)
  have hpre := (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo (rt9.thenDo rt10)
  refine ⟨s3, ((GuardedRunsLe.of_exact hpre).thenDo rs3).mono (by omega) (by omega),
    hps3, hinv_s3,
    (hfull3 .x18 (Or.inr (by decide))).trans ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hs2)))))))))),
    fun i hi => ?_⟩
  have hri := hr_out i hi
  dsimp only [DiagIsqrtMem.rEntry, DiagIsqrtMem.dEntry, ci, mi, PrimalCompressCfg.isqrtCfg] at hri
  rw [hri]; congr 2
  exact getU_congr fun w hw => by
    rw [dSub_entry_eq, show m.D_base + 8 * ((c.a + i) * c.L_D) + 8 * w = m.D_base + 8 * ((c.a + i) * c.L_D + w) by omega]
    have hlt : (c.a + i) * c.L_D + w < c.n * c.L_D := by
      have := Nat.mul_le_mul_right c.L_D (show c.a + i + 1 ≤ c.n by have := ctx.hc.hak_le_n; omega)
      rw [Nat.succ_mul] at this; omega
    exact hinv10.d_rdW ctx hlt

private theorem pm_stage3_nofloor {regions image base c m s0 s3 k_out}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s3)
    (hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k) (hf0 : c.enable_floor = 0)
    (hpc : s3.pc = pcAt (base + 46)) (hs2 : s3.getReg .x18 = BitVec.ofNat 64 k_out) :
    ∃ (s4 : State) (r_use m_use : Nat),
      GuardedRunsLe regions image s3 s4
        (20 + max (diagFloorTotalCyc (c.floorCfg k_out)) (findExtremumCyc k_out c.L_r))
        (20 + max (diagFloorTotalCyc (c.floorCfg k_out)) (findExtremumCyc k_out c.L_r)) ∧
      s4.pc = pcAt (base + 73) ∧ PMInv c m s0 s4 ∧
      s4.getReg .x18 = BitVec.ofNat 64 k_out ∧ s4.getReg .x19 = BitVec.ofNat 64 r_use ∧
      s4.getReg .x21 = BitVec.ofNat 64 m_use ∧
      BufOk regions image r_use (k_out * c.L_r) false ∧ BufOk regions image m_use c.L_r false ∧
      CompRoundMem.Disj m.d_buf (8 * (k_out * c.L_u0)) r_use (8 * (k_out * c.L_r)) ∧
      CompRoundMem.Disj m.d_buf (8 * (k_out * c.L_u0)) m_use (8 * c.L_r) ∧
      CompRoundMem.Disj m.work_ptr (8 * c.workWords) r_use (8 * (k_out * c.L_r)) ∧
      CompRoundMem.Disj m.work_ptr (8 * c.workWords) m_use (8 * c.L_r) ∧
      (∀ i < k_out, getU s4 (r_use + 8 * (i * c.L_r)) c.L_r = getU s3 (m.r_buf + 8 * (i * c.L_r)) c.L_r) ∧
      (∀ i < k_out, getU s4 (r_use + 8 * (i * c.L_r)) c.L_r ≤ getU s4 m_use c.L_r) ∧
      (∃ i₀ < k_out, getU s4 m_use c.L_r = getU s4 (r_use + 8 * (i₀ * c.L_r)) c.L_r) := by
  have hsl := ctx.sl_b3; have hpc0 : s3.pc = pcAt (base + 46 + 0) := hpc
  have hkr_le : k_out * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hkt
  have hkd_le : k_out * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hkt
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 4) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  have hx5_v : t1.getReg .x5 = BitVec.ofNat 64 0 := by rw [hx5_1, inv.desc_rdW ctx (by decide), ctx.hdesc.hfloor, hf0]
  obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, getReg_x0]) (pm_pcAt_br base (by omega) (by decide) (by decide))
  have hpc2' : t2.pc = pcAt (base + 46 + 20) := hp2
  have hx8_2 : t2.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr2 .x8).trans ((hr1 .x8 (by decide)).trans inv.hs0)
  obtain ⟨t3, rt3, hp3, hm3, hx10_3, hr3⟩ := step_ld_word (i := 21) (fetch_of_slice hsl (k := 20) (by decide) hpc2') hpc2' ctx.hm.hdesc (by decide) (by decide) hx8_2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx11_4, hr4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hp3) hp3 (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx12_5, hr5⟩ := step_ld_word (i := 8) (fetch_of_slice hsl (k := 22) (by decide) hp4) hp4 ctx.hm.hdesc (by decide) (by decide) ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans hx8_2)) (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx13_6, hr6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hp5) hp5 (by decide)
  rw [sext12_zero] at hx13_6
  obtain ⟨t7, rt7, hp7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hp6) hp6 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm7_3 : t7.mem = s3.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hsl_ext := ctx.sl_sub.2.2.2.1
  have hrb_t7 : BufOk regions (maskImage image (base + pcOffFindExt) dualFindExtremumCode.length)
      m.r_buf (k_out * c.L_r) false := ctx.hm.hr.toRead.sub (off := 0) (by omega)
  obtain ⟨u1, best, ru1_m, hpu1, hmu1, hcs_u1, hbest_lt, _, hx11_u1, hmax_u1, _⟩ :=
    dualFindExtremum_spec (ret := base + 71) (sliceAt_maskImage hsl_ext) hrb_t7
      hk1 (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega)
      ctx.hc.hLr_pos (by have := ctx.hc.hLr_bound; omega) (Or.inl rfl)
      (pm_base_lt ctx.hbase (by decide)) hp7 (by rw [hx1_7])
      ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans (hx10_3.trans ((by unfold rdW MachineState.getMem; rw [hm2, hm1] : rdW t2 _ = rdW s3 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hr_buf)))))))
      ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans (hx11_4.trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2)))))))
      ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans (hx12_5.trans ((by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1] : rdW t4 _ = rdW s3 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hLr)))))
      ((hr7 .x13 (by decide)).trans hx13_6)
  obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_ext dualFindExtremumCode_preservesSp ru1_m hcs_u1
  have hpu1' : u1.pc = pcAt (base + 46 + 25) := hpu1
  have hx8_u1 : u1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr :=
    (hfull_u1 .x8 (Or.inr (by decide))).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans hx8_2)))))
  obtain ⟨q1, rq1, hpq1, hmq1, hx19_q1, hrq1⟩ := step_ld_word (i := 21) (fetch_of_slice hsl (k := 25) (by decide) hpu1') hpu1' ctx.hm.hdesc (by decide) (by decide) hx8_u1 (by decide)
  obtain ⟨s4, rs4, hps4, hms4, hx21_s4, hrs4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hpq1) hpq1 (by decide)
  have hms4_3 : s4.mem = s3.mem := hms4.trans (hmq1.trans (hmu1.trans hm7_3))
  have hinv_s4 := inv.preserve ctx (MemExcept.of_mem_eq hms4_3 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr h1 _ h19 h21 => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl | hcs; · decide
        · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrs4 r h21).trans ((hrq1 r h19).trans ((hfull_u1 r hr).trans ((hr7 r h1).trans
        ((hr6 r hne.2.2.2.2).trans ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1))))))))))
  have hbest_sub : (best + 1) * c.L_r ≤ k_out * c.L_r := Nat.mul_le_mul_right c.L_r hbest_lt
  rw [Nat.succ_mul] at hbest_sub
  have hrun := ((GuardedRunsLe.of_exact ((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7)).thenDo ru1).thenDo (GuardedRunsLe.of_exact (rq1.thenDo rs4))
  refine ⟨s4, m.r_buf, m.r_buf + 8 * c.L_r * best, hrun.mono (by omega) (by omega),
    by simpa only [Nat.add_assoc] using hps4, hinv_s4,
    (hrs4 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans ((hfull_u1 .x18 (Or.inr (by decide))).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2))))))))),
    (hrs4 .x19 (by decide)).trans (hx19_q1.trans ((by unfold rdW MachineState.getMem; rw [hmu1, hm7_3] : rdW u1 _ = rdW s3 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hr_buf))),
    hx21_s4.trans ((hrq1 .x11 (by decide)).trans hx11_u1),
    ctx.hm.hr.toRead.sub (off := 0) (by omega),
    by rw [show m.r_buf + 8 * c.L_r * best = m.r_buf + 8 * (best * c.L_r) by ring]; exact ctx.hm.hr.toRead.sub (by omega),
    by rcases ctx.hm.hdisj_d_r with h | h <;> [left; right] <;> omega,
    by have : 8 * c.L_r * best = 8 * (best * c.L_r) := by ring
       rcases ctx.hm.hdisj_d_r with h | h <;> [left; right] <;> omega,
    by rcases ctx.hm.hdisj_r_w with h | h <;> [right; left] <;> omega,
    by have : 8 * c.L_r * best = 8 * (best * c.L_r) := by ring
       rcases ctx.hm.hdisj_r_w with h | h <;> [right; left] <;> omega,
    fun i _ => getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hms4_3],
    fun i hi => by
      rw [show getU s4 (m.r_buf + 8 * (i * c.L_r)) c.L_r = getU t7 (m.r_buf + 8 * c.L_r * i) c.L_r by rw [show 8 * c.L_r * i = 8 * (i * c.L_r) by ring]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hms4_3, hm7_3],
          show getU s4 (m.r_buf + 8 * c.L_r * best) c.L_r = getU t7 (m.r_buf + 8 * c.L_r * best) c.L_r from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hms4_3, hm7_3]]
      exact hmax_u1 rfl i hi,
    ⟨best, hbest_lt, by rw [show 8 * c.L_r * best = 8 * (best * c.L_r) by ring]⟩⟩

private theorem pm_stage3_withfloor {regions image base c m s0 s3 k_out}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s3)
    (hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k) (hf1 : c.enable_floor = 1)
    (hpc : s3.pc = pcAt (base + 46)) (hs2 : s3.getReg .x18 = BitVec.ofNat 64 k_out) :
    ∃ (s4 : State) (r_use m_use : Nat),
      GuardedRunsLe regions image s3 s4
        (20 + max (diagFloorTotalCyc (c.floorCfg k_out)) (findExtremumCyc k_out c.L_r))
        (20 + max (diagFloorTotalCyc (c.floorCfg k_out)) (findExtremumCyc k_out c.L_r)) ∧
      s4.pc = pcAt (base + 73) ∧ PMInv c m s0 s4 ∧
      s4.getReg .x18 = BitVec.ofNat 64 k_out ∧ s4.getReg .x19 = BitVec.ofNat 64 r_use ∧
      s4.getReg .x21 = BitVec.ofNat 64 m_use ∧
      BufOk regions image r_use (k_out * c.L_r) false ∧ BufOk regions image m_use c.L_r false ∧
      CompRoundMem.Disj m.d_buf (8 * (k_out * c.L_u0)) r_use (8 * (k_out * c.L_r)) ∧
      CompRoundMem.Disj m.d_buf (8 * (k_out * c.L_u0)) m_use (8 * c.L_r) ∧
      CompRoundMem.Disj m.work_ptr (8 * c.workWords) r_use (8 * (k_out * c.L_r)) ∧
      CompRoundMem.Disj m.work_ptr (8 * c.workWords) m_use (8 * c.L_r) ∧
      (∀ i < k_out, getU s4 (r_use + 8 * (i * c.L_r)) c.L_r = max (getU s3 (m.r_buf + 8 * (i * c.L_r)) c.L_r) (getU s0 m.tau_ptr c.L_r)) ∧
      (∀ i < k_out, getU s4 (r_use + 8 * (i * c.L_r)) c.L_r ≤ getU s4 m_use c.L_r) ∧
      (∃ i₀ < k_out, getU s4 m_use c.L_r = getU s4 (r_use + 8 * (i₀ * c.L_r)) c.L_r) := by
  have hsl := ctx.sl_b3; have hpc0 : s3.pc = pcAt (base + 46 + 0) := hpc
  have hw_lt : 15 ≤ c.workWords := by unfold PrimalCompressCfg.workWords; omega
  have hkr_le : k_out * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hkt
  have hkd_le : k_out * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hkt
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 4) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  have hx5_v : t1.getReg .x5 = BitVec.ofNat 64 1 := by rw [hx5_1, inv.desc_rdW ctx (by decide), ctx.hdesc.hfloor, hf1]
  obtain ⟨t2, rt2, hp2, hm2, hr2⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by rw [hx5_v, getReg_x0]; decide)
  have hinv2 := inv.preserve ctx (MemExcept.of_mem_eq (hm2.trans hm1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr _ _ _ _ => (hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))
  obtain ⟨t3, rt3, hp3, hw3, hf3, hr3⟩ := step_sd_word (i := 7) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hwork (by omega) (by decide) hinv2.hs1
  have hinv3 := hinv2.preserve ctx (fun a ha hne => hf3 a ha hne) (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩) (fun _ ⟨_, h2⟩ heq => by omega) (fun r _ _ _ _ _ => hr3 r)
  obtain ⟨t4, rt4, hp4, hw4, _, hf4, hr4, hinv4⟩ := pm_copy_desc_to_sub ctx hinv3 hsl (off := 3) (srcIdx := 8) (dstIdx := 8) (fetch_of_slice hsl (k := 3) (by decide) hp3) (fun u hu => fetch_of_slice hsl (k := 4) (by decide) hu) hp3 (by decide) (by decide) (by decide)
  obtain ⟨t5, rt5, hp5, hw5, _, hf5, hr5, hinv5⟩ := pm_copy_desc_to_sub ctx hinv4 hsl (off := 5) (srcIdx := 21) (dstIdx := 9) (fetch_of_slice hsl (k := 5) (by decide) hp4) (fun u hu => fetch_of_slice hsl (k := 6) (by decide) hu) hp4 (by decide) (by decide) (by decide)
  obtain ⟨t6, rt6, hp6, hw6, _, hf6, hr6, hinv6⟩ := pm_copy_desc_to_sub ctx hinv5 hsl (off := 7) (srcIdx := 19) (dstIdx := 10) (fetch_of_slice hsl (k := 7) (by decide) hp5) (fun u hu => fetch_of_slice hsl (k := 8) (by decide) hu) hp5 (by decide) (by decide) (by decide)
  obtain ⟨t7, rt7, hp7, hw7, _, hf7, hr7, hinv7⟩ := pm_copy_desc_to_sub ctx hinv6 hsl (off := 9) (srcIdx := 22) (dstIdx := 11) (fetch_of_slice hsl (k := 9) (by decide) hp6) (fun u hu => fetch_of_slice hsl (k := 10) (by decide) hu) hp6 (by decide) (by decide) (by decide)
  obtain ⟨t8, rt8, hp8, hw8, _, hf8, hr8, hinv8⟩ := pm_copy_desc_to_sub ctx hinv7 hsl (off := 11) (srcIdx := 23) (dstIdx := 12) (fetch_of_slice hsl (k := 11) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 12) (by decide) hu) hp7 (by decide) (by decide) (by decide)
  obtain ⟨t9, rt9, hp9, hm9, hx5_9, hr9⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, rt10, hp10, hw10, hf10, hr10⟩ := step_sd_word (i := 13) (fetch_of_slice hsl (k := 14) (by decide) hp9) hp9 ctx.hm.hwork (by omega) (by decide) ((hr9 .x9 (by decide)).trans hinv8.hs1)
  obtain ⟨t11, rt11, hp11, hm11, hx10_11, hr11⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, rt12, hp12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hp11) hp11 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv12 := hinv8.preserve ctx (fun a ha hne => by
      rw [show rdW t12 a = rdW t10 a by unfold rdW MachineState.getMem; rw [hm12, hm11], hf10 a ha hne]
      unfold rdW MachineState.getMem; rw [hm9])
    (fun a ha => by subst ha; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by omega)
    (fun r hr h1 _ _ _ => (hr12 r h1).trans ((hr11 r (fullCalleeSaved_ne_temp hr).2.2.2.1).trans ((hr10 r).trans (hr9 r (fullCalleeSaved_ne_temp hr).1))))
  let cf := c.floorCfg k_out
  let mf : DiagFloorMem := { desc_ptr := m.subDescPtr, r_in_ptr := m.r_buf, tau_ptr := m.tau_ptr, r_fl_ptr := m.rfl_buf, m_out_ptr := m.m_buf, scratch_ptr := m.subScrPtr }
  have hmf_ok : mf.Ok regions (maskImage image (base + pcOffDiagFloorMax) diagFloorMaxCode.length) cf := by
    have ⟨hsd, _, hscr⟩ := ctx.work_sub_ok
    have hscr_le : 10 ≤ c.subScratchWords := le_trans (le_max_left _ _) (le_max_right _ _)
    have hLr_pos := ctx.hc.hLr_pos
    have hkr_pos : 0 < k_out * c.L_r := Nat.mul_pos (by omega) hLr_pos
    refine ⟨hsd.toRead.sub (off := 0) (n := 7) (by decide), ctx.hm.hr.toRead.sub (off := 0) (by dsimp only [cf, PrimalCompressCfg.floorCfg]; omega),
      ctx.hm.htau hf1, (ctx.hm.hrfl hf1).sub (off := 0) (by dsimp only [cf, PrimalCompressCfg.floorCfg]; omega),
      ctx.hm.hm hf1, hscr.sub (off := 0) (by omega),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [cf, mf, PrimalCompressCfg.floorCfg]; rcases ctx.hm.hdisj_r_rfl hf1 with h | h <;> [left; right] <;> omega
    · dsimp only [cf, mf, PrimalCompressCfg.floorCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h
      exact ctx.hm.hro_tau hf1 (max m.rfl_buf m.tau_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inl ⟨hf1, by omega, by omega⟩))
    · dsimp only [cf, mf, PrimalCompressCfg.floorCfg]; rcases ctx.hm.hdisj_rfl_m hf1 with h | h <;> [left; right] <;> omega
    · dsimp only [cf, mf, PrimalCompressCfg.floorCfg]; rcases ctx.hm.hdisj_rfl_w hf1 with h | h <;> [left; right] <;> unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at * <;> omega
    · dsimp only [cf, mf, PrimalCompressCfg.floorCfg]; rcases ctx.hm.hdisj_r_m hf1 with h | h <;> [left; right] <;> omega
    · dsimp only [cf, mf, PrimalCompressCfg.floorCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h
      exact ctx.hm.hro_tau hf1 (max m.m_buf m.tau_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr (Or.inl ⟨hf1, by omega, by omega⟩)))
    · dsimp only [cf, mf, PrimalCompressCfg.floorCfg]; rcases ctx.hm.hdisj_m_w hf1 with h | h <;> [left; right] <;> unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at * <;> omega
    · dsimp only [cf, mf, PrimalCompressCfg.floorCfg]; rcases ctx.hm.hdisj_r_w with h | h <;> [right; left] <;> unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at * <;> omega
    · dsimp only [cf, mf, PrimalCompressCfg.floorCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h
      exact ctx.hm.hro_tau hf1 (max m.subScrPtr m.tau_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold PrimalCompressMem.subScrPtr at h ⊢; omega, by unfold PrimalCompressMem.subScrPtr at h; unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords; omega⟩)))))))
    · right; dsimp only [cf, mf]; unfold PrimalCompressMem.subDescPtr PrimalCompressMem.subScrPtr; omega
  have hlt64 := ctx.hm.hwork.lt_pow64
  have hmf_desc : mf.DescMatches cf t12 := by
    have hmeq : ∀ a, rdW t12 a = rdW t10 a := fun a => by unfold rdW MachineState.getMem; rw [hm12, hm11]
    have hmeq9 : ∀ a, rdW t9 a = rdW t8 a := fun a => by unfold rdW MachineState.getMem; rw [hm9]
    unfold DiagFloorMem.DescMatches; dsimp only [cf, mf, PrimalCompressCfg.floorCfg, PrimalCompressMem.subDescPtr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.work_ptr + 56 + 0 = m.work_ptr + 8 * 7 by omega, hw3, hr2 .x18, hr1 .x18 (by decide), hs2]
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show m.work_ptr + 56 + 8 = m.work_ptr + 8 * 8 by omega, hw4]; exact ctx.hdesc.hLr
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show m.work_ptr + 56 + 16 = m.work_ptr + 8 * 9 by omega, hw5]; exact ctx.hdesc.hr_buf
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show m.work_ptr + 56 + 24 = m.work_ptr + 8 * 10 by omega, hw6]; exact ctx.hdesc.htau_ptr
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, hf8 _ (by omega) (by omega), show m.work_ptr + 56 + 32 = m.work_ptr + 8 * 11 by omega, hw7]; exact ctx.hdesc.hrfl_buf
    · rw [hmeq, hf10 _ (by omega) (by omega), hmeq9, show m.work_ptr + 56 + 40 = m.work_ptr + 8 * 12 by omega, hw8]; exact ctx.hdesc.hm_buf
    · rw [hmeq, show m.work_ptr + 56 + 48 = m.work_ptr + 8 * 13 by omega, hw10, hx5_9, hinv8.hs1, pm_sext12_240, bv64_add]
  have hsl_df := ctx.sl_sub.2.2.1
  obtain ⟨u1, ru1_m, hpu1, hcs_u1, hmod_u1, hrfl_u1, hle_u1, hex_u1⟩ :=
    diagFloorMax_spec (ret := base + 63) (sliceAt_maskImage hsl_df) (ctx.hc.floor_valid hk1 hkt) hmf_ok hmf_desc
      (by rw [diagFloorMaxCode_length]; exact pm_base_add_lt ctx.hbase (by unfold pcOffDiagFloorMax; decide))
      (pm_base_lt ctx.hbase (by decide)) hp12 (by rw [hx1_12])
      (by rw [hr12 .x10 (by decide), hx10_11, hr10 .x9, hr9 .x9 (by decide), hinv8.hs1, pm_sext12_56, bv64_add])
  obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_df diagFloorMaxCode_preservesSp ru1_m hcs_u1
  have hinv_u1 := hinv12.preserve ctx hmod_u1
    (fun a ha => by
      unfold DiagFloorMem.ModRange at ha; dsimp only [cf, mf, PrimalCompressCfg.floorCfg] at ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨hf1, h1, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hf1, h1, h2⟩))
      · right; right; right; right; right; right; right
        have : 10 ≤ c.subScratchWords := le_trans (le_max_left _ _) (le_max_right _ _)
        unfold PrimalCompressMem.subScrPtr PrimalCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1, h2⟩ ha => by
      unfold DiagFloorMem.ModRange at ha; dsimp only [cf, mf, PrimalCompressCfg.floorCfg] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_rfl_w hf1 with hd | hd <;> unfold PrimalCompressCfg.workWords at * <;> omega
      · rcases ctx.hm.hdisj_m_w hf1 with hd | hd <;> unfold PrimalCompressCfg.workWords at * <;> omega
      · unfold PrimalCompressMem.subScrPtr at h3; omega)
    (fun r hr _ _ _ _ => hfull_u1 r hr)
  have hpu1' : u1.pc = pcAt (base + 46 + 17) := hpu1
  obtain ⟨q1, rq1, hpq1, hmq1, hx19_q1, hrq1⟩ := step_ld_word (i := 22) (fetch_of_slice hsl (k := 17) (by decide) hpu1') hpu1' ctx.hm.hdesc (by decide) (by decide) hinv_u1.hs0 (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx21_q2, hrq2⟩ := step_ld_word (i := 23) (fetch_of_slice hsl (k := 18) (by decide) hpq1) hpq1 ctx.hm.hdesc (by decide) (by decide) ((hrq1 .x8 (by decide)).trans hinv_u1.hs0) (by decide)
  obtain ⟨s4, rs4, hps4, hms4, hrs4⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hpq2) hpq2 (pm_pcAt_jl base (by omega) (by decide) (by decide))
  have hms4_u1 : s4.mem = u1.mem := hms4.trans (hmq2.trans hmq1)
  have hinv_s4 := hinv_u1.preserve ctx (MemExcept.of_mem_eq hms4_u1 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r _ _ _ h19 h21 => (hrs4 r).trans ((hrq2 r h21).trans (hrq1 r h19)))
  have hr_t12_s3 : ∀ i < k_out, getU t12 (m.r_buf + 8 * (i * c.L_r)) c.L_r = getU s3 (m.r_buf + 8 * (i * c.L_r)) c.L_r := fun i hi =>
    getU_congr fun w hw => by
      have hlt_r : m.r_buf + 8 * (i * c.L_r) + 8 * w < 2 ^ 64 := by
        have := ctx.hm.hr.lt_pow64; have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r (by omega); rw [Nat.succ_mul] at h1; omega
      have hnw : ∀ j < 14, m.r_buf + 8 * (i * c.L_r) + 8 * w ≠ m.work_ptr + 8 * j := fun j hj heq => by
        have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r (by omega); rw [Nat.succ_mul] at h1
        rcases ctx.hm.hdisj_r_w with hd | hd <;> unfold PrimalCompressCfg.workWords at * <;> omega
      rw [show rdW t12 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm12, hm11],
          hf10 _ hlt_r (hnw 13 (by decide)), show rdW t9 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm9],
          hf8 _ hlt_r (hnw 12 (by decide)), hf7 _ hlt_r (hnw 11 (by decide)), hf6 _ hlt_r (hnw 10 (by decide)),
          hf5 _ hlt_r (hnw 9 (by decide)), hf4 _ hlt_r (hnw 8 (by decide)), hf3 _ hlt_r (hnw 7 (by decide))]
      unfold rdW MachineState.getMem; rw [hm2, hm1]
  have htau_t12 : getU t12 m.tau_ptr c.L_r = getU s0 m.tau_ptr c.L_r := getU_congr fun w hw => hinv12.tau_rdW ctx hf1 hw
  have hpre := (((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo (rt11.thenDo rt12)
  have hrun := ((GuardedRunsLe.of_exact hpre).thenDo ru1).thenDo (GuardedRunsLe.of_exact ((rq1.thenDo rq2).thenDo rs4))
  refine ⟨s4, m.rfl_buf, m.m_buf, hrun.mono (by omega) (by omega), hps4, hinv_s4,
    (hrs4 .x18).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans ((hfull_u1 .x18 (Or.inr (by decide))).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans ((hr10 .x18).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2))))))))))))))),
    (hrs4 .x19).trans ((hrq2 .x19 (by decide)).trans (hx19_q1.trans ((hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hrfl_buf))),
    (hrs4 .x21).trans (hx21_q2.trans ((by unfold rdW MachineState.getMem; rw [hmq1] : rdW q1 _ = rdW u1 _).trans ((hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hm_buf))),
    (ctx.hm.hrfl hf1).toRead.sub (off := 0) (by omega), (ctx.hm.hm hf1).toRead,
    by rcases ctx.hm.hdisj_d_rfl hf1 with h | h <;> [left; right] <;> omega,
    by rcases ctx.hm.hdisj_d_m hf1 with h | h <;> [left; right] <;> omega,
    by rcases ctx.hm.hdisj_rfl_w hf1 with h | h <;> [right; left] <;> omega,
    by rcases ctx.hm.hdisj_m_w hf1 with h | h <;> [right; left] <;> omega,
    fun i hi => by
      have hri := hrfl_u1 i hi
      dsimp only [DiagFloorMem.rFlEntry, DiagFloorMem.rInEntry, cf, mf, PrimalCompressCfg.floorCfg] at hri
      rw [show getU s4 (m.rfl_buf + 8 * (i * c.L_r)) c.L_r = getU u1 (m.rfl_buf + 8 * (i * c.L_r)) c.L_r from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hms4_u1],
          hri, hr_t12_s3 i hi, htau_t12],
    fun i hi => by
      have hri := hrfl_u1 i hi; have hli := hle_u1 i hi
      dsimp only [DiagFloorMem.rFlEntry, DiagFloorMem.rInEntry, cf, mf, PrimalCompressCfg.floorCfg] at hri hli
      rw [show getU s4 (m.rfl_buf + 8 * (i * c.L_r)) c.L_r = getU u1 (m.rfl_buf + 8 * (i * c.L_r)) c.L_r from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hms4_u1],
          show getU s4 m.m_buf c.L_r = getU u1 m.m_buf c.L_r from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hms4_u1],
          hri]; exact hli,
    by obtain ⟨i₀, hi₀, hm_eq⟩ := hex_u1
       have hri := hrfl_u1 i₀ hi₀
       dsimp only [DiagFloorMem.rFlEntry, DiagFloorMem.rInEntry, cf, mf, PrimalCompressCfg.floorCfg] at hri hm_eq hi₀
       exact ⟨i₀, hi₀, by
         rw [show getU s4 m.m_buf c.L_r = getU u1 m.m_buf c.L_r from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hms4_u1],
             show getU s4 (m.rfl_buf + 8 * (i₀ * c.L_r)) c.L_r = getU u1 (m.rfl_buf + 8 * (i₀ * c.L_r)) c.L_r from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hms4_u1],
             hm_eq, hri]⟩⟩

theorem pm_stage3_floor_spec {regions image base c m s0 s3 k_out}
    (ctx : PMCtx regions image base c m s0) (inv : PMInv c m s0 s3)
    (hk1 : 1 ≤ k_out) (hkt : k_out ≤ c.k)
    (hpc : s3.pc = pcAt (base + 46)) (hs2 : s3.getReg .x18 = BitVec.ofNat 64 k_out) :
    ∃ (s4 : State) (r_use m_use : Nat),
      GuardedRunsLe regions image s3 s4
        (20 + max (diagFloorTotalCyc (c.floorCfg k_out)) (findExtremumCyc k_out c.L_r))
        (20 + max (diagFloorTotalCyc (c.floorCfg k_out)) (findExtremumCyc k_out c.L_r)) ∧
      s4.pc = pcAt (base + 73) ∧ PMInv c m s0 s4 ∧
      s4.getReg .x18 = BitVec.ofNat 64 k_out ∧ s4.getReg .x19 = BitVec.ofNat 64 r_use ∧
      s4.getReg .x21 = BitVec.ofNat 64 m_use ∧
      BufOk regions image r_use (k_out * c.L_r) false ∧ BufOk regions image m_use c.L_r false ∧
      CompRoundMem.Disj m.d_buf (8 * (k_out * c.L_u0)) r_use (8 * (k_out * c.L_r)) ∧
      CompRoundMem.Disj m.d_buf (8 * (k_out * c.L_u0)) m_use (8 * c.L_r) ∧
      CompRoundMem.Disj m.work_ptr (8 * c.workWords) r_use (8 * (k_out * c.L_r)) ∧
      CompRoundMem.Disj m.work_ptr (8 * c.workWords) m_use (8 * c.L_r) ∧
      (∀ i < k_out, getU s4 (r_use + 8 * (i * c.L_r)) c.L_r =
        if c.enable_floor = 1 then max (getU s3 (m.r_buf + 8 * (i * c.L_r)) c.L_r) (getU s0 m.tau_ptr c.L_r)
        else getU s3 (m.r_buf + 8 * (i * c.L_r)) c.L_r) ∧
      (∀ i < k_out, getU s4 (r_use + 8 * (i * c.L_r)) c.L_r ≤ getU s4 m_use c.L_r) ∧
      (∃ i₀ < k_out, getU s4 m_use c.L_r = getU s4 (r_use + 8 * (i₀ * c.L_r)) c.L_r) := by
  rcases ctx.hc.hfloor_flag with hf0 | hf1
  · simp only [hf0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    exact pm_stage3_nofloor ctx inv hk1 hkt hf0 hpc hs2
  · simp only [hf1, ↓reduceIte]
    exact pm_stage3_withfloor ctx inv hk1 hkt hf1 hpc hs2

end Compressor.Adapters
