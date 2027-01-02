import Submission.Compressor.Adapters.DualAMega
import Submission.Compressor.Dual.ModeB

/-!
# Dual Mode B Single-Call `JALR` Compression Core (`Compressor.Adapters.DualBMegaCore`)

Core definitions, relocatable RV64IM driver (`dualBCompressJalrCode`, `174` instrs; full
bundle `dualBCompressBundleCode`, `1,504` instrs), persistent driver invariant (`DBCtx`, `DBInv`),
and verified execution proofs for **Stages 0–4** of Dual Mode B (Dual-to-Primal):
- **Stage 0 (Prologue, `0..13`):** saves `ra, s0..s6` into `work_ptr[0..7]` (zero stack).
- **Stage 1 (Optional Trim + Zero-Copy Strided Pointers, `14..43`):** when `enable_trim = 1`,
  runs `dualSelectSuffixCode` on `D[a..a+k)`; shifts `a_act = a + s0_rel`, `k_out = k - s0_rel`,
  computes `D_act = D_base + 8*(a_act*L_D)` and `mu_act = MU_base + 8*((a_act*n + a_act)*L_inv)`
  (**ZERO copy RAM** on host `n × n` `MU`!).
- **Stage 2 (Optional Dual Cap, `44..56`):** when `enable_cap = 1`, copies `D_act` into `d_cap_buf`
  and clamps via `dualCapClampCode`.
- **Stage 3 (Zero-Copy Strided Reverse `W` + On-the-Fly `W * T = U`, `57..76`):** runs
  `dualReverseWStridedCode` directly on host strided `MU` (`row_stride = n`) → `W_buf`, then
  `dualWtuSolveCode` producing size-reduced `T_buf` (`|T_ij| ≤ 1/2`) and compact `int16_t` `U_buf`.
(Stages 4–7, master `dualBCompressJalr_spec`, and Mode B lift wrappers live in `DualBMega.lean`.)
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual

-- =====================================================================
-- Section 1: `codePreservesSp` & Address Helpers
-- =====================================================================

theorem dualWtuSolveCode_preservesSp : codePreservesSp dualWtuSolveCode = true := by
  unfold dualWtuSolveCode dualWtuMainCode
  have hm : codePreservesSp (wtuPrologueCode ++ wtuColInitCode ++ wtuRowInitCode ++ wtuDotLoopCode ++
      wtuRoundUCode ++ wtuSubTCode ++ wtuColEndCode ++ wtuEpilogueCode) = true :=
    codePreservesSp_append (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
      (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
        (by decide) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
    (codePreservesSp_append hm (by decide)) (by decide)) (by decide)) (by decide)) (by decide)

theorem dualLiftModeBCode_preservesSp : codePreservesSp dualLiftModeBCode = true := by
  unfold dualLiftModeBCode
  exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
    (by decide) (by decide)) (by decide)) (by decide)

theorem db_base_lt {base k : Nat} (hb : 0x1000 + 4 * (base + 1504) < 2 ^ 64) (hk : k ≤ 1504) :
    0x1000 + 4 * (base + k) < 2 ^ 64 := by omega

theorem db_base_add_lt {base off len : Nat} (hb : 0x1000 + 4 * (base + 1504) < 2 ^ 64)
    (hk : off + len ≤ 1504) :
    0x1000 + 4 * (base + off + len) < 2 ^ 64 := by omega

-- =====================================================================
-- Section 2: `DualBCompressCfg`, `DualBCompressMem` & Relocatable Code
-- =====================================================================

/-- Configuration parameters for the single-call `dualBCompressJalr` mega-wrapper
operating zero-copy on host window `[a, a + k)` inside an `n × n` Cholesky table. -/
structure DualBCompressCfg where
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
  w_inv       : Nat
  L_mu_lo     : Nat
  w_lo        : Nat
  L_acc       : Nat
  L_out       : Nat
  deriving DecidableEq, Repr

namespace DualBCompressCfg

abbrev L_inv (c : DualBCompressCfg) : Nat := c.w_inv + 1
abbrev L_u0  (c : DualBCompressCfg) : Nat := c.L_Z + c.L_res

def wtuCfg (c : DualBCompressCfg) (k_out : Nat) : WtuCfg :=
  { k := k_out, w_inv := c.w_inv }

def scaleCfg (c : DualBCompressCfg) (k_out : Nat) : ScaleCfg :=
  { k := k_out, L_D := c.L_D, L_Z := c.L_Z, L_res := c.L_res, w_sqrt := c.w_sqrt, modeB := 1 }

def crCfg (c : DualBCompressCfg) (k_out : Nat) : CompRoundStridedCfg :=
  { base := { k := k_out, L_Z := c.L_Z, L_res := c.L_res, L_mu_hi := c.L_inv,
              w_hi := c.w_inv, L_mu_lo := c.L_mu_lo, w_lo := c.w_lo, L_acc := c.L_acc }
    row_stride_hi := k_out
    row_stride_lo := k_out }

def subScratchWords (c : DualBCompressCfg) : Nat :=
  max (c.wtuCfg c.k).scratchWords (max (c.scaleCfg c.k).scratchWords (c.crCfg c.k).scratchWords)

/-- Total 64-bit words required at `work_ptr`: `32` driver/sub-descriptor/save words
(`8` regSave + `16` sub-desc + `8` sub-regSave) plus peak reusable sub-kernel scratch. -/
def workWords (c : DualBCompressCfg) : Nat :=
  32 + c.subScratchWords

structure Valid (c : DualBCompressCfg) : Prop where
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
  hwinv_pos   : 1 ≤ c.w_inv
  hwinv_bound : c.w_inv < 2 ^ 18
  hLlo_pos    : 1 ≤ c.L_mu_lo
  hwlo_le     : c.w_lo ≤ c.L_mu_lo
  hwlo_fit    : c.w_lo + c.L_u0 ≤ c.L_acc
  hLacc_ge    : 2 * max c.L_res c.L_mu_lo ≤ c.L_acc
  hL_sum      : c.L_Z + c.L_res + c.L_inv + c.L_mu_lo + c.L_acc < 2 ^ 19
  hLout_ge    : c.L_Z ≤ c.L_out
  hLout_bound : c.L_out < 2 ^ 18
  htrim_prod  : c.enable_trim = 1 → c.k * c.k * (64 * c.L_D * 2 ^ 24) < 2 ^ 64
  hulo0_eq    : c.enable_ulo = 0 → c.L_mu_lo = c.L_inv ∧ c.w_lo = c.w_inv
  hulo1_fit   : c.enable_ulo = 1 → c.w_lo ≤ c.w_inv ∧ (c.w_inv - c.w_lo) + c.L_mu_lo ≤ c.L_inv

theorem Valid.wtu_valid {c : DualBCompressCfg} (h : c.Valid) {k_out : Nat}
    (h1 : 1 ≤ k_out) (h2 : k_out ≤ c.k) : (c.wtuCfg k_out).Valid := by
  have := h.hak_le_n; have := h.hn_bound
  exact ⟨h1, by dsimp only [wtuCfg]; omega, h.hwinv_pos, h.hwinv_bound⟩

theorem Valid.scale_valid {c : DualBCompressCfg} (h : c.Valid) {k_out : Nat}
    (h1 : 1 ≤ k_out) (h2 : k_out ≤ c.k) : (c.scaleCfg k_out).Valid := by
  have := h.hak_le_n; have := h.hn_bound
  exact ⟨h1, by dsimp only [scaleCfg]; omega, h.hLD_pos, h.hLD_bound, h.hLZ_pos, h.hLZ_bound,
    h.hLres_pos, h.hLres_bound, h.hw_pos, h.hw_le, Or.inr rfl⟩

theorem Valid.cr_valid {c : DualBCompressCfg} (h : c.Valid) {k_out : Nat}
    (h1 : 1 ≤ k_out) (h2 : k_out ≤ c.k) : (c.crCfg k_out).Valid := by
  have hkn : k_out ≤ c.n := by have := h.hak_le_n; omega
  have hnb := h.hn_bound; have hLs := h.hL_sum
  have hwhi_fit : c.w_inv + (c.L_Z + c.L_res) ≤ 2 * max (c.L_Z + c.L_res) c.L_inv := by
    have hle1 : c.L_Z + c.L_res ≤ max (c.L_Z + c.L_res) c.L_inv := le_max_left _ _
    have hle2 : c.L_inv ≤ max (c.L_Z + c.L_res) c.L_inv := le_max_right _ _
    unfold L_inv at *; omega
  exact ⟨⟨h1, h.hLZ_pos, h.hLres_pos, by dsimp only [crCfg]; unfold L_inv; omega, h.hLlo_pos, by dsimp only [crCfg]; unfold L_inv; omega,
    h.hwlo_le, hwhi_fit, h.hwlo_fit, h.hLacc_ge, by dsimp only [crCfg]; omega, by dsimp only [crCfg]; omega⟩,
    le_rfl, by dsimp only [crCfg]; omega, le_rfl, by dsimp only [crCfg]; omega⟩

theorem crCfg_scratch_le {c : DualBCompressCfg} {k_out : Nat} (hle : k_out ≤ c.k) :
    (c.crCfg k_out).scratchWords ≤ (c.crCfg c.k).scratchWords := by
  unfold CompRoundStridedCfg.scratchWords crCfg
  dsimp only [CompRoundStridedCfg.k, CompRoundStridedCfg.L_Z, CompRoundStridedCfg.L_res,
    CompRoundStridedCfg.L_mu_hi, CompRoundStridedCfg.L_mu_lo, CompRoundStridedCfg.L_acc,
    CompRoundStridedCfg.L_u0, CompRoundStridedCfg.L_mul_hi, CompRoundStridedCfg.L_mul_lo,
    CompRoundCfg.L_u0, CompRoundCfg.L_mul_hi, CompRoundCfg.L_mul_lo]
  have := Nat.mul_le_mul_right (max c.L_res c.L_mu_lo) hle
  omega

theorem wtuCfg_scratch_eq (c : DualBCompressCfg) (k_out : Nat) :
    (c.wtuCfg k_out).scratchWords = (c.wtuCfg c.k).scratchWords := rfl

theorem scaleCfg_scratch_eq (c : DualBCompressCfg) (k_out : Nat) :
    (c.scaleCfg k_out).scratchWords = (c.scaleCfg c.k).scratchWords := rfl

end DualBCompressCfg

/-- Memory pointers for `dualBCompressJalrCode` (`29`-dword descriptor at `desc_ptr`). -/
structure DualBCompressMem where
  desc_ptr     : Nat
  D_base       : Nat
  MU_base      : Nat
  tau_sq_ptr   : Nat
  H_ptr        : Nat
  d_cap_buf    : Nat
  W_buf        : Nat
  T_buf        : Nat
  U_buf        : Nat
  d_buf        : Nat
  u_lo_buf     : Nat
  z_buf        : Nat
  yukon_in_ptr : Nat
  log_buf      : Nat
  work_ptr     : Nat
  deriving DecidableEq, Repr

namespace DualBCompressMem

abbrev subDescPtr (m : DualBCompressMem) : Nat := m.work_ptr + 64
abbrev regSavePtr (m : DualBCompressMem) : Nat := m.work_ptr + 192
abbrev subScrPtr  (m : DualBCompressMem) : Nat := m.work_ptr + 256

/-- Every byte potentially modified by `dualBCompressJalrCode`:
host `D_base`, `MU_base`, `tau_sq_ptr`, `H_ptr`, `desc_ptr` are strictly read-only, AND
optional buffers (`log_buf`, `d_cap_buf`, `u_lo_buf`) are untouched when their flags are `0`! -/
def ModRange (c : DualBCompressCfg) (m : DualBCompressMem) (a : Nat) : Prop :=
  (c.enable_trim = 1 ∧ InRange a m.log_buf (m.log_buf + 8 * c.k)) ∨
  (c.enable_cap = 1 ∧ InRange a m.d_cap_buf (m.d_cap_buf + 8 * (c.k * c.L_D))) ∨
  InRange a m.W_buf (m.W_buf + 8 * (c.k * c.k * c.L_inv)) ∨
  InRange a m.T_buf (m.T_buf + 8 * (c.k * c.k * c.L_inv)) ∨
  InRange a m.U_buf (m.U_buf + 8 * halfWordsFor (colUpperCount c.k)) ∨
  InRange a m.d_buf (m.d_buf + 8 * (c.k * c.L_u0)) ∨
  (c.enable_ulo = 1 ∧ InRange a m.u_lo_buf (m.u_lo_buf + 8 * (c.k * c.k * c.L_mu_lo))) ∨
  InRange a m.z_buf (m.z_buf + 8 * (c.k * c.k * c.L_Z)) ∨
  InRange a m.yukon_in_ptr (m.yukon_in_ptr + 8 * (1 + c.k * c.k * c.L_out)) ∨
  InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)

structure DescMatches (c : DualBCompressCfg) (m : DualBCompressMem) (s : State) : Prop where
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
  hwinv     : rdW s (m.desc_ptr + 80)  = BitVec.ofNat 64 c.w_inv
  hLlo      : rdW s (m.desc_ptr + 88)  = BitVec.ofNat 64 c.L_mu_lo
  hwlo      : rdW s (m.desc_ptr + 96)  = BitVec.ofNat 64 c.w_lo
  hLacc     : rdW s (m.desc_ptr + 104) = BitVec.ofNat 64 c.L_acc
  hLout     : rdW s (m.desc_ptr + 112) = BitVec.ofNat 64 c.L_out
  hD_base   : rdW s (m.desc_ptr + 120) = BitVec.ofNat 64 m.D_base
  hMU_base  : rdW s (m.desc_ptr + 128) = BitVec.ofNat 64 m.MU_base
  htau_ptr  : rdW s (m.desc_ptr + 136) = BitVec.ofNat 64 m.tau_sq_ptr
  hH_ptr    : rdW s (m.desc_ptr + 144) = BitVec.ofNat 64 m.H_ptr
  hdcap_buf : rdW s (m.desc_ptr + 152) = BitVec.ofNat 64 m.d_cap_buf
  hW_buf    : rdW s (m.desc_ptr + 160) = BitVec.ofNat 64 m.W_buf
  hT_buf    : rdW s (m.desc_ptr + 168) = BitVec.ofNat 64 m.T_buf
  hU_buf    : rdW s (m.desc_ptr + 176) = BitVec.ofNat 64 m.U_buf
  hd_buf    : rdW s (m.desc_ptr + 184) = BitVec.ofNat 64 m.d_buf
  hulo_buf  : rdW s (m.desc_ptr + 192) = BitVec.ofNat 64 m.u_lo_buf
  hz_buf    : rdW s (m.desc_ptr + 200) = BitVec.ofNat 64 m.z_buf
  hyukon    : rdW s (m.desc_ptr + 208) = BitVec.ofNat 64 m.yukon_in_ptr
  hlog_buf  : rdW s (m.desc_ptr + 216) = BitVec.ofNat 64 m.log_buf
  hwork_ptr : rdW s (m.desc_ptr + 224) = BitVec.ofNat 64 m.work_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : DualBCompressCfg) (m : DualBCompressMem) : Prop where
  hdesc        : BufOk regions image m.desc_ptr 29 false
  hD           : BufOk regions image m.D_base (c.n * c.L_D) false
  hMU          : BufOk regions image m.MU_base (c.n * c.n * c.L_inv) false
  htau         : c.enable_cap = 1 → BufOk regions image m.tau_sq_ptr c.L_D false
  hH           : BufOk regions image m.H_ptr c.L_Z false
  hdcap        : c.enable_cap = 1 → BufOk regions image m.d_cap_buf (c.k * c.L_D) true
  hW           : BufOk regions image m.W_buf (c.k * c.k * c.L_inv) true
  hT           : BufOk regions image m.T_buf (c.k * c.k * c.L_inv) true
  hU           : HalfBufOk regions image m.U_buf (colUpperCount c.k) true
  hd           : BufOk regions image m.d_buf (c.k * c.L_u0) true
  hulo         : c.enable_ulo = 1 → BufOk regions image m.u_lo_buf (c.k * c.k * c.L_mu_lo) true
  hz           : BufOk regions image m.z_buf (c.k * c.k * c.L_Z) true
  hyukon       : BufOk regions image m.yukon_in_ptr (1 + c.k * c.k * c.L_out) true
  hlog         : c.enable_trim = 1 → BufOk regions image m.log_buf c.k true
  hwork        : BufOk regions image m.work_ptr c.workWords true
  -- Read-only inputs disjoint from all mutable buffers
  hro_desc     : ∀ a, InRange a m.desc_ptr (m.desc_ptr + 232) → ¬m.ModRange c a
  hro_D        : ∀ a, InRange a m.D_base (m.D_base + 8 * (c.n * c.L_D)) → ¬m.ModRange c a
  hro_MU       : ∀ a, InRange a m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_inv)) → ¬m.ModRange c a
  hro_tau      : c.enable_cap = 1 → ∀ a, InRange a m.tau_sq_ptr (m.tau_sq_ptr + 8 * c.L_D) → ¬m.ModRange c a
  hro_H        : ∀ a, InRange a m.H_ptr (m.H_ptr + 8 * c.L_Z) → ¬m.ModRange c a
  -- Pairwise disjointness among simultaneously live mutable buffers
  hdisj_log_w  : c.enable_trim = 1 → CompRoundMem.Disj m.log_buf (8 * c.k) m.work_ptr (8 * c.workWords)
  hdisj_dcap_W : c.enable_cap = 1 → CompRoundMem.Disj m.d_cap_buf (8 * (c.k * c.L_D)) m.W_buf (8 * (c.k * c.k * c.L_inv))
  hdisj_dcap_T : c.enable_cap = 1 → CompRoundMem.Disj m.d_cap_buf (8 * (c.k * c.L_D)) m.T_buf (8 * (c.k * c.k * c.L_inv))
  hdisj_dcap_U : c.enable_cap = 1 → CompRoundMem.Disj m.d_cap_buf (8 * (c.k * c.L_D)) m.U_buf (8 * halfWordsFor (colUpperCount c.k))
  hdisj_dcap_d : c.enable_cap = 1 → CompRoundMem.Disj m.d_cap_buf (8 * (c.k * c.L_D)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_dcap_w : c.enable_cap = 1 → CompRoundMem.Disj m.d_cap_buf (8 * (c.k * c.L_D)) m.work_ptr (8 * c.workWords)
  hdisj_W_T    : CompRoundMem.Disj m.W_buf (8 * (c.k * c.k * c.L_inv)) m.T_buf (8 * (c.k * c.k * c.L_inv))
  hdisj_W_U    : CompRoundMem.Disj m.W_buf (8 * (c.k * c.k * c.L_inv)) m.U_buf (8 * halfWordsFor (colUpperCount c.k))
  hdisj_W_w    : CompRoundMem.Disj m.W_buf (8 * (c.k * c.k * c.L_inv)) m.work_ptr (8 * c.workWords)
  hdisj_T_U    : CompRoundMem.Disj m.T_buf (8 * (c.k * c.k * c.L_inv)) m.U_buf (8 * halfWordsFor (colUpperCount c.k))
  hdisj_T_d    : CompRoundMem.Disj m.T_buf (8 * (c.k * c.k * c.L_inv)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_T_ulo  : c.enable_ulo = 1 → CompRoundMem.Disj m.T_buf (8 * (c.k * c.k * c.L_inv)) m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo))
  hdisj_T_z    : CompRoundMem.Disj m.T_buf (8 * (c.k * c.k * c.L_inv)) m.z_buf (8 * (c.k * c.k * c.L_Z))
  hdisj_T_w    : CompRoundMem.Disj m.T_buf (8 * (c.k * c.k * c.L_inv)) m.work_ptr (8 * c.workWords)
  hdisj_U_d    : CompRoundMem.Disj m.U_buf (8 * halfWordsFor (colUpperCount c.k)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_U_ulo  : c.enable_ulo = 1 → CompRoundMem.Disj m.U_buf (8 * halfWordsFor (colUpperCount c.k)) m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo))
  hdisj_U_z    : CompRoundMem.Disj m.U_buf (8 * halfWordsFor (colUpperCount c.k)) m.z_buf (8 * (c.k * c.k * c.L_Z))
  hdisj_U_yk   : CompRoundMem.Disj m.U_buf (8 * halfWordsFor (colUpperCount c.k)) m.yukon_in_ptr (8 * (1 + c.k * c.k * c.L_out))
  hdisj_U_w    : CompRoundMem.Disj m.U_buf (8 * halfWordsFor (colUpperCount c.k)) m.work_ptr (8 * c.workWords)
  hdisj_d_w    : CompRoundMem.Disj m.d_buf (8 * (c.k * c.L_u0)) m.work_ptr (8 * c.workWords)
  hdisj_ulo_d  : c.enable_ulo = 1 → CompRoundMem.Disj m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_ulo_w  : c.enable_ulo = 1 → CompRoundMem.Disj m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo)) m.work_ptr (8 * c.workWords)
  hdisj_z_d    : CompRoundMem.Disj m.z_buf (8 * (c.k * c.k * c.L_Z)) m.d_buf (8 * (c.k * c.L_u0))
  hdisj_z_ulo  : c.enable_ulo = 1 → CompRoundMem.Disj m.z_buf (8 * (c.k * c.k * c.L_Z)) m.u_lo_buf (8 * (c.k * c.k * c.L_mu_lo))
  hdisj_z_w    : CompRoundMem.Disj m.z_buf (8 * (c.k * c.k * c.L_Z)) m.work_ptr (8 * c.workWords)
  hdisj_yk_z   : CompRoundMem.Disj m.yukon_in_ptr (8 * (1 + c.k * c.k * c.L_out)) m.z_buf (8 * (c.k * c.k * c.L_Z))
  hdisj_yk_w   : CompRoundMem.Disj m.yukon_in_ptr (8 * (1 + c.k * c.k * c.L_out)) m.work_ptr (8 * c.workWords)

end DualBCompressMem

-- Sub-kernel offsets inside `dualBCompressBundleCode` (total `1,504` instrs)
def dbOffSel    : Nat := 174
def dbOffCopy   : Nat := 288
def dbOffCap    : Nat := 298
def dbOffRevW   : Nat := 326
def dbOffWtu    : Nat := 357
def dbOffExt    : Nat := 635
def dbOffScale  : Nat := 668
def dbOffPrepLo : Nat := 1034
def dbOffCR     : Nat := 1100
def dbOffYukon  : Nat := 1469

-- Block 0: Prologue (`0..13`, 14 instrs)
def dbPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (224 : BitVec 12))          -- 0:  work_ptr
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

-- Block 1: Optional `dualSelectSuffixCode` + zero-copy active pointers (`14..43`, 30 instrs)
def dbTrimCode : List Instruction :=
  [ .base (.LD   .x5  .x8  (24  : BitVec 12))          -- 14: enable_trim
  , .base (.BEQ  .x5  .x0  (relBranchOff 15 28))       -- 15: if 0 goto 28
  , .base (.LD   .x5  .x8  (8   : BitVec 12))          -- 16: a
  , .base (.LD   .x11 .x8  (48  : BitVec 12))          -- 17: L_D
  , .base (.MUL  .x5  .x5  .x11)                       -- 18: a * L_D
  , .base (.SLLI .x5  .x5  (3#6))                      -- 19: 8 * a * L_D
  , .base (.LD   .x6  .x8  (120 : BitVec 12))          -- 20: D_base
  , .base (.ADD  .x10 .x6  .x5)                        -- 21: D_sub
  , .base (.ADDI .x12 .x18 (0   : BitVec 12))          -- 22: k
  , .base (.LD   .x13 .x8  (216 : BitVec 12))          -- 23: log_buf
  , .base (.ADDI .x14 .x9  (192 : BitVec 12))          -- 24: regSavePtr
  , .base (.JAL  .x1  (relJalOff 25 dbOffSel))         -- 25: call dualSelectSuffix
  , .base (.ADDI .x19 .x10 (0   : BitVec 12))          -- 26: s3 = s0_rel
  , .base (.ADDI .x18 .x11 (0   : BitVec 12))          -- 27: s2 = k_out
  , .base (.LD   .x5  .x8  (8   : BitVec 12))          -- 28: a
  , .base (.ADD  .x5  .x5  .x19)                       -- 29: a_act = a + s0_rel
  , .base (.LD   .x6  .x8  (48  : BitVec 12))          -- 30: L_D
  , .base (.MUL  .x6  .x5  .x6)                        -- 31: a_act * L_D
  , .base (.SLLI .x6  .x6  (3#6))                      -- 32: 8 * a_act * L_D
  , .base (.LD   .x7  .x8  (120 : BitVec 12))          -- 33: D_base
  , .base (.ADD  .x20 .x7  .x6)                        -- 34: s4 = D_act
  , .base (.LD   .x6  .x8  (0   : BitVec 12))          -- 35: n
  , .base (.MUL  .x6  .x5  .x6)                        -- 36: a_act * n
  , .base (.ADD  .x6  .x6  .x5)                        -- 37: a_act * n + a_act
  , .base (.LD   .x7  .x8  (80  : BitVec 12))          -- 38: w_inv
  , .base (.ADDI .x7  .x7  (1   : BitVec 12))          -- 39: L_inv = w_inv + 1
  , .base (.MUL  .x6  .x6  .x7)                        -- 40: (a_act * n + a_act) * L_inv
  , .base (.SLLI .x6  .x6  (3#6))                      -- 41: * 8
  , .base (.LD   .x7  .x8  (128 : BitVec 12))          -- 42: MU_base
  , .base (.ADD  .x21 .x7  .x6)                        -- 43: s5 = mu_act
  ]

-- Block 2: Optional `biCopy + dualCapClamp` (`44..56`, 13 instrs)
def dbCapCode : List Instruction :=
  [ .base (.LD   .x5  .x8  (32  : BitVec 12))          -- 44: enable_cap
  , .base (.BEQ  .x5  .x0  (relBranchOff 45 57))       -- 45: if 0 goto 57
  , .base (.LD   .x10 .x8  (152 : BitVec 12))          -- 46: d_cap_buf
  , .base (.ADDI .x11 .x20 (0   : BitVec 12))          -- 47: D_act
  , .base (.LD   .x5  .x8  (48  : BitVec 12))          -- 48: L_D
  , .base (.MUL  .x12 .x18 .x5)                        -- 49: k_out * L_D
  , .base (.JAL  .x1  (relJalOff 50 dbOffCopy))        -- 50: call biCopy
  , .base (.LD   .x20 .x8  (152 : BitVec 12))          -- 51: s4 = d_cap_buf
  , .base (.ADDI .x10 .x20 (0   : BitVec 12))          -- 52: R_ptr = d_cap_buf
  , .base (.LD   .x11 .x8  (136 : BitVec 12))          -- 53: tau_sq_ptr
  , .base (.ADDI .x12 .x18 (0   : BitVec 12))          -- 54: k_out
  , .base (.LD   .x13 .x8  (48  : BitVec 12))          -- 55: L_D
  , .base (.JAL  .x1  (relJalOff 56 dbOffCap))         -- 56: call dualCapClamp
  ]

-- Block 3: Zero-copy `dualReverseWStrided` + `dualWtuSolve` (`57..76`, 20 instrs)
def dbRevWtuCode : List Instruction :=
  [ .base (.LD   .x10 .x8  (160 : BitVec 12))          -- 57: W_buf
  , .base (.ADDI .x11 .x21 (0   : BitVec 12))          -- 58: mu_act
  , .base (.LD   .x12 .x8  (0   : BitVec 12))          -- 59: n (row_stride)
  , .base (.ADDI .x13 .x18 (0   : BitVec 12))          -- 60: k_out
  , .base (.LD   .x14 .x8  (80  : BitVec 12))          -- 61: w_inv
  , .base (.ADDI .x14 .x14 (1   : BitVec 12))          -- 62: L_inv = w_inv + 1
  , .base (.JAL  .x1  (relJalOff 63 dbOffRevW))        -- 63: call dualReverseWStrided
  , .base (.SD   .x22 .x18 (0   : BitVec 12))          -- 64: sub[0] = k_out
  , .base (.LD   .x5  .x8  (80  : BitVec 12))          -- 65: w_inv
  , .base (.SD   .x22 .x5  (8   : BitVec 12))          -- 66: sub[1] = w_inv
  , .base (.LD   .x5  .x8  (160 : BitVec 12))          -- 67: W_buf
  , .base (.SD   .x22 .x5  (16  : BitVec 12))          -- 68: sub[2] = W_buf
  , .base (.LD   .x5  .x8  (168 : BitVec 12))          -- 69: T_buf
  , .base (.SD   .x22 .x5  (24  : BitVec 12))          -- 70: sub[3] = T_buf
  , .base (.LD   .x5  .x8  (176 : BitVec 12))          -- 71: U_buf
  , .base (.SD   .x22 .x5  (32  : BitVec 12))          -- 72: sub[4] = U_buf
  , .base (.ADDI .x5  .x9  (256 : BitVec 12))          -- 73: subScrPtr = work_ptr + 256
  , .base (.SD   .x22 .x5  (40  : BitVec 12))          -- 74: sub[5] = subScrPtr
  , .base (.ADDI .x10 .x22 (0   : BitVec 12))          -- 75: a0 = subDescPtr
  , .base (.JAL  .x1  (relJalOff 76 dbOffWtu))         -- 76: call dualWtuSolve
  ]

-- Block 4: `dualFindExtremum(1)` + `dualScalePrep(modeB=1)` (`77..102`, 26 instrs)
def dbExtScaleCode : List Instruction :=
  [ .base (.ADDI .x10 .x20 (0   : BitVec 12))          -- 77: d_use
  , .base (.ADDI .x11 .x18 (0   : BitVec 12))          -- 78: k_out
  , .base (.LD   .x12 .x8  (48  : BitVec 12))          -- 79: L_D
  , .base (.ADDI .x13 .x0  (1   : BitVec 12))          -- 80: findMin = 1 (min)
  , .base (.JAL  .x1  (relJalOff 81 dbOffExt))         -- 81: call dualFindExtremum -> x11 = d_min_ptr
  , .base (.SD   .x22 .x18 (0   : BitVec 12))          -- 82: sub[0] = k_out
  , .base (.LD   .x5  .x8  (48  : BitVec 12))          -- 83: L_D
  , .base (.SD   .x22 .x5  (8   : BitVec 12))          -- 84: sub[1] = L_D
  , .base (.LD   .x5  .x8  (56  : BitVec 12))          -- 85: L_Z
  , .base (.SD   .x22 .x5  (16  : BitVec 12))          -- 86: sub[2] = L_Z
  , .base (.LD   .x5  .x8  (64  : BitVec 12))          -- 87: L_res
  , .base (.SD   .x22 .x5  (24  : BitVec 12))          -- 88: sub[3] = L_res
  , .base (.LD   .x5  .x8  (72  : BitVec 12))          -- 89: w_sqrt
  , .base (.SD   .x22 .x5  (32  : BitVec 12))          -- 90: sub[4] = w_sqrt
  , .base (.ADDI .x5  .x0  (1   : BitVec 12))          -- 91: modeB = 1
  , .base (.SD   .x22 .x5  (40  : BitVec 12))          -- 92: sub[5] = 1
  , .base (.SD   .x22 .x20 (48  : BitVec 12))          -- 93: sub[6] = d_use
  , .base (.SD   .x22 .x11 (56  : BitVec 12))          -- 94: sub[7] = d_min_ptr
  , .base (.LD   .x5  .x8  (144 : BitVec 12))          -- 95: H_ptr
  , .base (.SD   .x22 .x5  (64  : BitVec 12))          -- 96: sub[8] = H_ptr
  , .base (.LD   .x5  .x8  (184 : BitVec 12))          -- 97: d_buf
  , .base (.SD   .x22 .x5  (72  : BitVec 12))          -- 98: sub[9] = d_buf
  , .base (.ADDI .x5  .x9  (256 : BitVec 12))          -- 99: subScrPtr = work_ptr + 256
  , .base (.SD   .x22 .x5  (80  : BitVec 12))          -- 100: sub[10] = subScrPtr
  , .base (.ADDI .x10 .x22 (0   : BitVec 12))          -- 101: a0 = subDescPtr
  , .base (.JAL  .x1  (relJalOff 102 dbOffScale))      -- 102: call dualScalePrep
  ]

-- Block 5: Optional `dualPrepULoStridedCode` on dense `T_buf` (`103..123`, 21 instrs)
def dbULoCode : List Instruction :=
  [ .base (.LD   .x5  .x8  (40  : BitVec 12))          -- 103: enable_ulo
  , .base (.BEQ  .x5  .x0  (relBranchOff 104 124))     -- 104: if 0 goto 124
  , .base (.SD   .x22 .x18 (0   : BitVec 12))          -- 105: sub[0] = k_out
  , .base (.LD   .x5  .x8  (80  : BitVec 12))          -- 106: w_inv
  , .base (.ADDI .x6  .x5  (1   : BitVec 12))          -- 107: L_inv = w_inv + 1
  , .base (.SD   .x22 .x6  (8   : BitVec 12))          -- 108: sub[1] = L_inv
  , .base (.LD   .x6  .x8  (88  : BitVec 12))          -- 109: L_mu_lo
  , .base (.SD   .x22 .x6  (16  : BitVec 12))          -- 110: sub[2] = L_mu_lo
  , .base (.LD   .x6  .x8  (96  : BitVec 12))          -- 111: w_lo
  , .base (.SUB  .x5  .x5  .x6)                        -- 112: sh = w_inv - w_lo
  , .base (.SD   .x22 .x5  (24  : BitVec 12))          -- 113: sub[3] = sh
  , .base (.LD   .x5  .x8  (168 : BitVec 12))          -- 114: T_buf
  , .base (.SD   .x22 .x5  (32  : BitVec 12))          -- 115: sub[4] = T_buf
  , .base (.LD   .x5  .x8  (192 : BitVec 12))          -- 116: u_lo_buf
  , .base (.SD   .x22 .x5  (40  : BitVec 12))          -- 117: sub[5] = u_lo_buf
  , .base (.ADDI .x5  .x9  (192 : BitVec 12))          -- 118: regSavePtr = work_ptr + 192
  , .base (.SD   .x22 .x5  (48  : BitVec 12))          -- 119: sub[6] = regSavePtr
  , .base (.SD   .x22 .x18 (56  : BitVec 12))          -- 120: sub[7] = k_out (T_buf stride)
  , .base (.ADDI .x10 .x22 (0   : BitVec 12))          -- 121: a0 = subDescPtr
  , .base (.JAL  .x1  (relJalOff 122 dbOffPrepLo))     -- 122: call dualPrepULoStrided
  , .base (.JAL  .x0  (relJalOff 123 124))             -- 123: nop-jump to 124
  ]

-- Block 6: `compRoundTriStridedCode` on `T_buf` (`124..156`, 33 instrs)
def dbCompRoundCode : List Instruction :=
  [ .base (.SD   .x22 .x18 (0   : BitVec 12))          -- 124: sub[0] = k_out
  , .base (.LD   .x5  .x8  (56  : BitVec 12))          -- 125: L_Z
  , .base (.SD   .x22 .x5  (8   : BitVec 12))          -- 126: sub[1] = L_Z
  , .base (.LD   .x5  .x8  (64  : BitVec 12))          -- 127: L_res
  , .base (.SD   .x22 .x5  (16  : BitVec 12))          -- 128: sub[2] = L_res
  , .base (.LD   .x5  .x8  (80  : BitVec 12))          -- 129: w_inv
  , .base (.ADDI .x6  .x5  (1   : BitVec 12))          -- 130: L_inv = w_inv + 1
  , .base (.SD   .x22 .x6  (24  : BitVec 12))          -- 131: sub[3] = L_inv
  , .base (.SD   .x22 .x5  (32  : BitVec 12))          -- 132: sub[4] = w_inv
  , .base (.LD   .x5  .x8  (88  : BitVec 12))          -- 133: L_mu_lo
  , .base (.SD   .x22 .x5  (40  : BitVec 12))          -- 134: sub[5] = L_mu_lo
  , .base (.LD   .x5  .x8  (96  : BitVec 12))          -- 135: w_lo
  , .base (.SD   .x22 .x5  (48  : BitVec 12))          -- 136: sub[6] = w_lo
  , .base (.LD   .x5  .x8  (104 : BitVec 12))          -- 137: L_acc
  , .base (.SD   .x22 .x5  (56  : BitVec 12))          -- 138: sub[7] = L_acc
  , .base (.LD   .x5  .x8  (184 : BitVec 12))          -- 139: d_buf
  , .base (.SD   .x22 .x5  (64  : BitVec 12))          -- 140: sub[8] = d_buf
  , .base (.LD   .x5  .x8  (168 : BitVec 12))          -- 141: T_buf
  , .base (.SD   .x22 .x5  (72  : BitVec 12))          -- 142: sub[9] = T_buf
  , .base (.LD   .x6  .x8  (40  : BitVec 12))          -- 143: enable_ulo
  , .base (.BEQ  .x6  .x0  (relBranchOff 144 146))     -- 144: if 0 keep x5 = T_buf
  , .base (.LD   .x5  .x8  (192 : BitVec 12))          -- 145: x5 = u_lo_buf
  , .base (.SD   .x22 .x5  (80  : BitVec 12))          -- 146: sub[10] = ulo_use
  , .base (.LD   .x5  .x8  (200 : BitVec 12))          -- 147: z_buf
  , .base (.SD   .x22 .x5  (88  : BitVec 12))          -- 148: sub[11] = z_buf
  , .base (.ADDI .x5  .x9  (256 : BitVec 12))          -- 149: subScrPtr
  , .base (.SD   .x22 .x5  (96  : BitVec 12))          -- 150: sub[12] = subScrPtr
  , .base (.SD   .x22 .x18 (104 : BitVec 12))          -- 151: sub[13] = k_out (stride_hi)
  , .base (.SD   .x22 .x18 (112 : BitVec 12))          -- 152: sub[14] = k_out (stride_lo)
  , .base (.ADDI .x10 .x22 (0   : BitVec 12))          -- 153: a0 = subDescPtr
  , .base (.JAL  .x1  (relJalOff 154 dbOffCR))         -- 154: call compRoundTriStrided
  , .base (.JAL  .x0  (relJalOff 155 157))             -- 155: skip pad
  , .base (.ADDI .x0  .x0  (0   : BitVec 12))          -- 156: pad
  ]

-- Block 7: `formatYukonInputCode` + epilogue (`157..172`, 16 instrs)
def dbYukonEpiCode : List Instruction :=
  [ .base (.LD   .x10 .x8  (208 : BitVec 12))          -- 157: yukon_in_ptr
  , .base (.LD   .x11 .x8  (200 : BitVec 12))          -- 158: z_buf
  , .base (.ADDI .x12 .x18 (0   : BitVec 12))          -- 159: k_out
  , .base (.LD   .x13 .x8  (56  : BitVec 12))          -- 160: L_Z
  , .base (.LD   .x14 .x8  (112 : BitVec 12))          -- 161: L_out
  , .base (.JAL  .x1  (relJalOff 162 dbOffYukon))      -- 162: call formatYukonInput
  , .base (.ADDI .x10 .x18 (0   : BitVec 12))          -- 163: a0 = k_out
  , .base (.ADDI .x11 .x19 (0   : BitVec 12))          -- 164: a1 = s0_rel
  , .base (.LD   .x1  .x9  (0   : BitVec 12))          -- 165: restore ra
  , .base (.LD   .x8  .x9  (8   : BitVec 12))          -- 166: restore s0
  , .base (.LD   .x18 .x9  (24  : BitVec 12))          -- 167: restore s2
  , .base (.LD   .x19 .x9  (32  : BitVec 12))          -- 168: restore s3
  , .base (.LD   .x20 .x9  (40  : BitVec 12))          -- 169: restore s4
  , .base (.LD   .x21 .x9  (48  : BitVec 12))          -- 170: restore s5
  , .base (.LD   .x22 .x9  (56  : BitVec 12))          -- 171: restore s6
  , .base (.LD   .x9  .x9  (16  : BitVec 12))          -- 172: restore s1 LAST
  ]

def dualBCompressCore : List Instruction :=
  dbPrologueCode ++ dbTrimCode ++ dbCapCode ++ dbRevWtuCode ++
  dbExtScaleCode ++ dbULoCode ++ dbCompRoundCode ++ dbYukonEpiCode

def dualBCompressJalrCode : List Instruction :=
  jalrWrapCode dualBCompressCore

/-- Full self-contained, 100%-relocatable Dual Mode B single-call `JALR` compression bundle
(`1,504` instructions = `174` driver + `1,330` sub-kernels). ZERO copy RAM on host `n × n` `MU`. -/
def dualBCompressBundleCode : List Instruction :=
  dualBCompressJalrCode ++ dualSelectSuffixCode ++ biCopyCode ++ dualCapClampCode ++
  dualReverseWStridedCode ++ dualWtuSolveCode ++ dualFindExtremumCode ++ dualScalePrepCode ++
  dualPrepULoStridedCode ++ compRoundTriStridedCode ++ formatYukonInputCode

theorem dbPrologueCode_len : dbPrologueCode.length = 14 := rfl
theorem dbTrimCode_len : dbTrimCode.length = 30 := rfl
theorem dbCapCode_len : dbCapCode.length = 13 := rfl
theorem dbRevWtuCode_len : dbRevWtuCode.length = 20 := rfl
theorem dbExtScaleCode_len : dbExtScaleCode.length = 26 := rfl
theorem dbULoCode_len : dbULoCode.length = 21 := rfl
theorem dbCompRoundCode_len : dbCompRoundCode.length = 33 := rfl
theorem dbYukonEpiCode_len : dbYukonEpiCode.length = 16 := rfl

theorem dualBCompressCore_length : dualBCompressCore.length = 173 := by
  unfold dualBCompressCore
  simp only [List.length_append, dbPrologueCode_len, dbTrimCode_len, dbCapCode_len,
    dbRevWtuCode_len, dbExtScaleCode_len, dbULoCode_len, dbCompRoundCode_len, dbYukonEpiCode_len]

theorem dualBCompressJalrCode_length : dualBCompressJalrCode.length = 174 := by
  unfold dualBCompressJalrCode; rw [jalrWrapCode_length, dualBCompressCore_length]

theorem dualBCompressBundleCode_length : dualBCompressBundleCode.length = 1504 := by
  unfold dualBCompressBundleCode
  simp only [List.length_append, dualBCompressJalrCode_length, dualSelectSuffixCode_length,
    biCopyCode_length, dualCapClampCode_length, dualReverseWStridedCode_length,
    dualWtuSolveCode_length, dualFindExtremumCode_length, dualScalePrepCode_length,
    dualPrepULoStridedCode_length, compRoundTriStridedCode_length, formatYukonInputCode_length]

theorem dualBCompressCore_encodable : dualBCompressCore.all isEncodable = true := by
  unfold dualBCompressCore; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩

theorem dualBCompressBundleCode_encodable : dualBCompressBundleCode.all isEncodable = true := by
  unfold dualBCompressBundleCode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨jalrWrapCode_encodable dualBCompressCore_encodable, dualSelectSuffixCode_encodable⟩,
    biCopyCode_encodable⟩, dualCapClampCode_encodable⟩, dualReverseWStridedCode_encodable⟩,
    dualWtuSolveCode_encodable⟩, dualFindExtremumCode_encodable⟩, dualScalePrepCode_encodable⟩,
    dualPrepULoStridedCode_encodable⟩, compRoundTriStridedCode_encodable⟩, formatYukonInputCode_encodable⟩

theorem dualBCompressJalrCode_preservesSp : codePreservesSp dualBCompressJalrCode = true :=
  jalrWrapCode_preservesSp (by
    unfold dualBCompressCore
    exact codePreservesSp_append (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
      (codePreservesSp_append (codePreservesSp_append (codePreservesSp_append
        (by decide) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))

/-- Exact proven RV64IM cycle bound for `dualBCompressJalrCode`. -/
def dualBCompressJalrCyc (c : DualBCompressCfg) (k_out : Nat) : Nat :=
  14 +
  (34 + (40 + c.k * (716 + 7 * c.L_D))) +
  (14 + (3 + 8 * (k_out * c.L_D)) + (5 + k_out * (17 + 18 * c.L_D))) +
  (20 + reverseWStridedCyc k_out c.L_inv + wtuTotalCyc (c.wtuCfg k_out)) +
  (26 + findExtremumCyc k_out c.L_D + scaleTotalCyc (c.scaleCfg k_out)) +
  (21 + prepULoStridedCyc k_out c.L_mu_lo) +
  (32 + crsTotalCyc (c.crCfg k_out)) +
  (17 + formatYukonInputCyc k_out c.L_Z c.L_out)

-- =====================================================================
-- Section 3: Persistent Driver Context & Invariant (`DBCtx`, `DBInv`)
-- =====================================================================

structure DBCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : DualBCompressCfg) (m : DualBCompressMem) (s0 : State) : Prop where
  hslice : SliceAt image base dualBCompressBundleCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 1504) < 2 ^ 64

theorem DBCtx.sl_drv {regions image base c m s0} (ctx : DBCtx regions image base c m s0) :
    SliceAt image base dualBCompressJalrCode :=
  ctx.hslice.left.left.left.left.left.left.left.left.left.left

theorem DBCtx.sl_core {regions image base c m s0} (ctx : DBCtx regions image base c m s0) :
    SliceAt image base dualBCompressCore :=
  jalrWrap_body ctx.sl_drv

theorem DBCtx.sl_sub {regions image base c m s0} (ctx : DBCtx regions image base c m s0) :
    SliceAt image (base + dbOffSel) dualSelectSuffixCode ∧
    SliceAt image (base + dbOffCopy) biCopyCode ∧
    SliceAt image (base + dbOffCap) dualCapClampCode ∧
    SliceAt image (base + dbOffRevW) dualReverseWStridedCode ∧
    SliceAt image (base + dbOffWtu) dualWtuSolveCode ∧
    SliceAt image (base + dbOffExt) dualFindExtremumCode ∧
    SliceAt image (base + dbOffScale) dualScalePrepCode ∧
    SliceAt image (base + dbOffPrepLo) dualPrepULoStridedCode ∧
    SliceAt image (base + dbOffCR) compRoundTriStridedCode ∧
    SliceAt image (base + dbOffYukon) formatYukonInputCode := by
  have h := ctx.hslice
  have h1 : SliceAt image base (dualBCompressJalrCode ++ (dualSelectSuffixCode ++ (biCopyCode ++
      (dualCapClampCode ++ (dualReverseWStridedCode ++ (dualWtuSolveCode ++
      (dualFindExtremumCode ++ (dualScalePrepCode ++ (dualPrepULoStridedCode ++
      (compRoundTriStridedCode ++ formatYukonInputCode)))))))))) := by
    unfold dualBCompressBundleCode at h; simp only [List.append_assoc] at h; exact h
  have r1 := h1.right; rw [dualBCompressJalrCode_length] at r1
  have r2 := r1.right; rw [dualSelectSuffixCode_length, Nat.add_assoc] at r2
  have r3 := r2.right; rw [biCopyCode_length, Nat.add_assoc] at r3
  have r4 := r3.right; rw [dualCapClampCode_length, Nat.add_assoc] at r4
  have r5 := r4.right; rw [dualReverseWStridedCode_length, Nat.add_assoc] at r5
  have r6 := r5.right; rw [dualWtuSolveCode_length, Nat.add_assoc] at r6
  have r7 := r6.right; rw [dualFindExtremumCode_length, Nat.add_assoc] at r7
  have r8 := r7.right; rw [dualScalePrepCode_length, Nat.add_assoc] at r8
  have r9 := r8.right; rw [dualPrepULoStridedCode_length, Nat.add_assoc] at r9
  have r10 := r9.right; rw [compRoundTriStridedCode_length, Nat.add_assoc] at r10
  exact ⟨r1.left, r2.left, r3.left, r4.left, r5.left, r6.left, r7.left, r8.left, r9.left, r10⟩

private theorem db_core_blocks {image base} (h : SliceAt image base dualBCompressCore) :
    SliceAt image base dbPrologueCode ∧
    SliceAt image (base + 14) dbTrimCode ∧
    SliceAt image (base + 44) dbCapCode ∧
    SliceAt image (base + 57) dbRevWtuCode ∧
    SliceAt image (base + 77) dbExtScaleCode ∧
    SliceAt image (base + 103) dbULoCode ∧
    SliceAt image (base + 124) dbCompRoundCode ∧
    SliceAt image (base + 157) dbYukonEpiCode := by
  have h1 : SliceAt image base (dbPrologueCode ++ (dbTrimCode ++ (dbCapCode ++
      (dbRevWtuCode ++ (dbExtScaleCode ++ (dbULoCode ++ (dbCompRoundCode ++ dbYukonEpiCode))))))) := by
    unfold dualBCompressCore at h; simp only [List.append_assoc] at h; exact h
  have r1 := h1.right; rw [dbPrologueCode_len] at r1
  have r2 := r1.right; rw [dbTrimCode_len, Nat.add_assoc] at r2
  have r3 := r2.right; rw [dbCapCode_len, Nat.add_assoc] at r3
  have r4 := r3.right; rw [dbRevWtuCode_len, Nat.add_assoc] at r4
  have r5 := r4.right; rw [dbExtScaleCode_len, Nat.add_assoc] at r5
  have r6 := r5.right; rw [dbULoCode_len, Nat.add_assoc] at r6
  have r7 := r6.right; rw [dbCompRoundCode_len, Nat.add_assoc] at r7
  exact ⟨h1.left, r1.left, r2.left, r3.left, r4.left, r5.left, r6.left, r7⟩

theorem DBCtx.sl_b0 {regions image base c m s0} (ctx : DBCtx regions image base c m s0) : SliceAt image base dbPrologueCode := (db_core_blocks ctx.sl_core).1
theorem DBCtx.sl_b1 {regions image base c m s0} (ctx : DBCtx regions image base c m s0) : SliceAt image (base + 14) dbTrimCode := (db_core_blocks ctx.sl_core).2.1
theorem DBCtx.sl_b2 {regions image base c m s0} (ctx : DBCtx regions image base c m s0) : SliceAt image (base + 44) dbCapCode := (db_core_blocks ctx.sl_core).2.2.1
theorem DBCtx.sl_b3 {regions image base c m s0} (ctx : DBCtx regions image base c m s0) : SliceAt image (base + 57) dbRevWtuCode := (db_core_blocks ctx.sl_core).2.2.2.1
theorem DBCtx.sl_b4 {regions image base c m s0} (ctx : DBCtx regions image base c m s0) : SliceAt image (base + 77) dbExtScaleCode := (db_core_blocks ctx.sl_core).2.2.2.2.1
theorem DBCtx.sl_b5 {regions image base c m s0} (ctx : DBCtx regions image base c m s0) : SliceAt image (base + 103) dbULoCode := (db_core_blocks ctx.sl_core).2.2.2.2.2.1
theorem DBCtx.sl_b6 {regions image base c m s0} (ctx : DBCtx regions image base c m s0) : SliceAt image (base + 124) dbCompRoundCode := (db_core_blocks ctx.sl_core).2.2.2.2.2.2.1
theorem DBCtx.sl_b7 {regions image base c m s0} (ctx : DBCtx regions image base c m s0) : SliceAt image (base + 157) dbYukonEpiCode := (db_core_blocks ctx.sl_core).2.2.2.2.2.2.2

theorem DBCtx.work_sub_ok {regions image base c m s0} (ctx : DBCtx regions image base c m s0) :
    BufOk regions image m.subDescPtr 15 true ∧
    BufOk regions image m.regSavePtr 8 true ∧
    BufOk regions image m.subScrPtr c.subScratchWords true := by
  have hw := ctx.hm.hwork
  refine ⟨hw.sub (off := 8) (n := 15) (by unfold DualBCompressCfg.workWords; omega),
    hw.sub (off := 24) (n := 8) (by unfold DualBCompressCfg.workWords; omega),
    hw.sub (off := 32) (n := c.subScratchWords) (by unfold DualBCompressCfg.workWords; omega)⟩

structure DBInv (c : DualBCompressCfg) (m : DualBCompressMem) (s0 st : State) : Prop where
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

theorem DBInv.preserve {regions image base c m s0 st st'} {P : Nat → Prop}
    (inv : DBInv c m s0 st) (ctx : DBCtx regions image base c m s0)
    (hme : MemExcept st st' P)
    (hP_sub : ∀ a, P a → m.ModRange c a)
    (hP_nosv : ∀ a, InRange a m.work_ptr (m.work_ptr + 64) → ¬P a)
    (hreg : ∀ r, IsFullCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → st'.getReg r = st.getReg r) :
    DBInv c m s0 st' := by
  have hlt := ctx.hm.hwork.lt_pow64
  have hw8 : 8 ≤ c.workWords := by unfold DualBCompressCfg.workWords; omega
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

theorem DBInv.desc_rdW {regions image base c m s0 st} (inv : DBInv c m s0 st)
    (ctx : DBCtx regions image base c m s0) {idx : Nat} (hidx : idx < 29) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (ctx.hm.hro_desc _ ⟨by omega, by omega⟩)

theorem DBInv.d_rdW {regions image base c m s0 st} (inv : DBInv c m s0 st)
    (ctx : DBCtx regions image base c m s0) {idx : Nat} (hidx : idx < c.n * c.L_D) :
    rdW st (m.D_base + 8 * idx) = rdW s0 (m.D_base + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hD.lt_pow64; omega) (ctx.hm.hro_D _ ⟨by omega, by omega⟩)

theorem DBInv.mu_rdW {regions image base c m s0 st} (inv : DBInv c m s0 st)
    (ctx : DBCtx regions image base c m s0) {idx : Nat} (hidx : idx < c.n * c.n * c.L_inv) :
    rdW st (m.MU_base + 8 * idx) = rdW s0 (m.MU_base + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hMU.lt_pow64; omega) (ctx.hm.hro_MU _ ⟨by omega, by omega⟩)

theorem DBInv.tau_rdW {regions image base c m s0 st} (inv : DBInv c m s0 st)
    (ctx : DBCtx regions image base c m s0) (hc1 : c.enable_cap = 1) {idx : Nat} (hidx : idx < c.L_D) :
    rdW st (m.tau_sq_ptr + 8 * idx) = rdW s0 (m.tau_sq_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := (ctx.hm.htau hc1).lt_pow64; omega) (ctx.hm.hro_tau hc1 _ ⟨by omega, by omega⟩)

theorem DBInv.H_rdW {regions image base c m s0 st} (inv : DBInv c m s0 st)
    (ctx : DBCtx regions image base c m s0) {idx : Nat} (hidx : idx < c.L_Z) :
    rdW st (m.H_ptr + 8 * idx) = rdW s0 (m.H_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hH.lt_pow64; omega) (ctx.hm.hro_H _ ⟨by omega, by omega⟩)

theorem db_copy_desc_to_sub {regions : MemoryRegions} {image : Image} {base bOff off srcIdx dstIdx : Nat}
    {c : DualBCompressCfg} {m : DualBCompressMem} {s0 st : State} {blk : List Instruction}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 st)
    (hsl : SliceAt image (base + bOff) blk)
    (hld : fetch image st = some (.base (.LD .x5 .x8 (BitVec.ofNat 12 (8 * srcIdx)))))
    (hsd : ∀ u, u.pc = pcAt (base + bOff + off + 1) →
      fetch image u = some (.base (.SD .x22 .x5 (BitVec.ofNat 12 (8 * dstIdx)))))
    (hpc : st.pc = pcAt (base + bOff + off)) (hsrc : srcIdx < 29) (hdst : dstIdx < 15) :
    ∃ u : State, GuardedRuns regions image st u 2 2 ∧
      u.pc = pcAt (base + bOff + (off + 2)) ∧
      rdW u (m.subDescPtr + 8 * dstIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      u.getReg .x5 = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.subDescPtr + 8 * dstIdx → rdW u a = rdW st a) ∧
      (∀ r, r ≠ .x5 → u.getReg r = st.getReg r) ∧ DBInv c m s0 u := by
  have _ := hsl
  have hdeq : rdW st (m.desc_ptr + 8 * srcIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) := inv.desc_rdW ctx hsrc
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word hld hpc ctx.hm.hdesc hsrc (by omega) inv.hs0 (by decide)
  obtain ⟨u, ru, hpu, hwr, hfr, hru⟩ := step_sd_word (hsd t1 hp1) hp1 ctx.work_sub_ok.1 hdst (by omega) ((hr1 .x22 (by decide)).trans inv.hs6)
  have hme : MemExcept st u (fun a => a = m.subDescPtr + 8 * dstIdx) := fun a ha hne =>
    (hfr a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1])
  have hinv_u : DBInv c m s0 u := inv.preserve ctx hme
    (fun a ha => by subst ha; right; right; right; right; right; right; right; right; right; unfold DualBCompressMem.subDescPtr DualBCompressCfg.workWords; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by unfold DualBCompressMem.subDescPtr at heq; omega)
    (fun r hr _ _ _ _ _ => (hru r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))
  exact ⟨u, rt1.thenDo ru, by simpa only [Nat.add_assoc] using hpu,
    hwr.trans (hx5_1.trans hdeq), (hru .x5).trans (hx5_1.trans hdeq),
    fun a ha hne => (hfr a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1]),
    fun r h5 => (hru r).trans (hr1 r h5), hinv_u⟩

theorem db_sd_sub {regions : MemoryRegions} {image : Image} {base bOff off dstIdx : Nat}
    {c : DualBCompressCfg} {m : DualBCompressMem} {s0 st : State} {reg : Reg}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 st)
    (hsd : fetch image st = some (.base (.SD .x22 reg (BitVec.ofNat 12 (8 * dstIdx)))))
    (hpc : st.pc = pcAt (base + bOff + off)) (hdst : dstIdx < 15) :
    ∃ u : State, GuardedRuns regions image st u 1 1 ∧
      u.pc = pcAt (base + bOff + (off + 1)) ∧
      rdW u (m.subDescPtr + 8 * dstIdx) = st.getReg reg ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.subDescPtr + 8 * dstIdx → rdW u a = rdW st a) ∧
      (∀ r, u.getReg r = st.getReg r) ∧ DBInv c m s0 u := by
  obtain ⟨u, ru, hpu, hwr, hfr, hru⟩ := step_sd_word hsd hpc ctx.work_sub_ok.1 hdst (by omega) inv.hs6
  have hinv_u := inv.preserve ctx (fun a ha hne => hfr a ha hne)
    (fun a ha => by subst ha; right; right; right; right; right; right; right; right; right; unfold DualBCompressMem.subDescPtr DualBCompressCfg.workWords; exact ⟨by omega, by omega⟩)
    (fun _ ⟨_, h2⟩ heq => by unfold DualBCompressMem.subDescPtr at heq; omega)
    (fun r _ _ _ _ _ _ => hru r)
  exact ⟨u, ru, by simpa only [Nat.add_assoc] using hpu, hwr, hfr, hru, hinv_u⟩

-- =====================================================================
-- Section 4: Stages 0–3 (`Prologue`, `Trim`, `Cap`, `RevW + WtuSolve`)
-- =====================================================================

private theorem db_prologue_save {regions image base c m s0}
    (ctx : DBCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ t9 : State, GuardedRuns regions image s0 t9 9 9 ∧
      t9.pc = pcAt (base + 9) ∧ MemExcept s0 t9 (m.ModRange c) ∧
      t9.getReg .x5 = BitVec.ofNat 64 m.work_ptr ∧
      (∀ r, r ≠ .x5 → t9.getReg r = s0.getReg r) ∧
      rdW t9 (m.work_ptr + 0)  = s0.getReg .x1  ∧ rdW t9 (m.work_ptr + 8)  = s0.getReg .x8  ∧
      rdW t9 (m.work_ptr + 16) = s0.getReg .x9  ∧ rdW t9 (m.work_ptr + 24) = s0.getReg .x18 ∧
      rdW t9 (m.work_ptr + 32) = s0.getReg .x19 ∧ rdW t9 (m.work_ptr + 40) = s0.getReg .x20 ∧
      rdW t9 (m.work_ptr + 48) = s0.getReg .x21 ∧ rdW t9 (m.work_ptr + 56) = s0.getReg .x22 := by
  have hsl := ctx.sl_b0; have hw_lt : 8 ≤ c.workWords := by unfold DualBCompressCfg.workWords; omega
  have hpc0 : s0.pc = pcAt (base + 0) := by rwa [Nat.add_zero]
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 28) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) hx10 (by decide)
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
    have hnw : ∀ j < 8, a ≠ m.work_ptr + 8 * j := fun j hj heq => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))))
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

theorem db_prologue_spec {regions image base c m s0}
    (ctx : DBCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 14 14 ∧
      s1.pc = pcAt (base + 14) ∧ DBInv c m s0 s1 ∧
      s1.getReg .x18 = BitVec.ofNat 64 c.k ∧
      s1.getReg .x19 = BitVec.ofNat 64 0 := by
  have hsl := ctx.sl_b0
  obtain ⟨t9, r1_9, hp9, hmem9, hx5_9, hr9_s0, hsv9⟩ := db_prologue_save ctx hpc hx10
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

private theorem db_stage1_ptrs {regions image base c m s0 st s0_rel k_out}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 st)
    (hs0_lt : s0_rel < c.k) (_hk_eq : k_out = c.k - s0_rel)
    (hpc : st.pc = pcAt (base + 28))
    (hs2 : st.getReg .x18 = BitVec.ofNat 64 k_out)
    (hs3 : st.getReg .x19 = BitVec.ofNat 64 s0_rel) :
    let a_act := c.a + s0_rel
    ∃ s2 : State, GuardedRuns regions image st s2 16 19 ∧
      s2.pc = pcAt (base + 44) ∧ s2.mem = st.mem ∧ DBInv c m s0 s2 ∧
      s2.getReg .x18 = BitVec.ofNat 64 k_out ∧ s2.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      s2.getReg .x20 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D a_act) ∧
      s2.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_inv c.n a_act) := by
  dsimp only; have hsl := ctx.sl_b1
  have hpc0 : st.pc = pcAt (base + 14 + 14) := by simpa only [Nat.add_assoc] using hpc
  have ha_lt : c.a + s0_rel < c.n := by have := ctx.hc.hak_le_n; omega
  have haD_lt : (c.a + s0_rel) * c.L_D < 2 ^ 61 := by
    have := Nat.mul_le_mul (show c.a + s0_rel ≤ 2 ^ 15 by have := ctx.hc.hn_bound; omega) (show c.L_D ≤ 2 ^ 12 by have := ctx.hc.hLD_bound; omega); omega
  have haMU_lt : ((c.a + s0_rel) * c.n + (c.a + s0_rel)) * c.L_inv < 2 ^ 61 := by
    have h1 : (c.a + s0_rel) * c.n + (c.a + s0_rel) ≤ 2 ^ 15 * 2 ^ 15 + 2 ^ 15 := by
      have := Nat.mul_le_mul (show c.a + s0_rel ≤ 2 ^ 15 by have := ctx.hc.hn_bound; omega) ctx.hc.hn_bound; have := ctx.hc.hn_bound; omega
    have h2 : ((c.a + s0_rel) * c.n + (c.a + s0_rel)) * c.L_inv ≤ (2 ^ 15 * 2 ^ 15 + 2 ^ 15) * 2 ^ 19 :=
      Nat.mul_le_mul h1 (by have := ctx.hc.hL_sum; omega)
    omega
  obtain ⟨q1, rq1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 14) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  obtain ⟨q2, rq2, hp2, hm2, hx5_2, hr2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hp1) hp1 (by decide)
  have hx8_2 : q2.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)
  obtain ⟨q3, rq3, hp3, hm3, hx6_3, hr3⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 16) (by decide) hp2) hp2 ctx.hm.hdesc (by decide) (by decide) hx8_2 (by decide)
  obtain ⟨q4, rq4, hp4, hm4, hx6_4, hr4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hp3) hp3 (by decide)
  obtain ⟨q5, rq5, hp5, hm5, hx6_5, hr5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp4) hp4 (by decide)
  have hx8_5 : q5.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans hx8_2))
  obtain ⟨q6, rq6, hp6, hm6, hx7_6, hr6⟩ := step_ld_word (i := 15) (fetch_of_slice hsl (k := 19) (by decide) hp5) hp5 ctx.hm.hdesc (by decide) (by decide) hx8_5 (by decide)
  obtain ⟨q7, rq7, hp7, hm7, hx20_7, hr7⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp6) hp6 (by decide)
  have hx8_7 : q7.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans hx8_5)
  obtain ⟨q8, rq8, hp8, hm8, hx6_8, hr8⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 21) (by decide) hp7) hp7 ctx.hm.hdesc (by decide) (by decide) hx8_7 (by decide)
  obtain ⟨q9, rq9, hp9, hm9, hx6_9, hr9⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hp8) hp8 (by decide)
  obtain ⟨q10, rq10, hp10, hm10, hx6_10, hr10⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hp9) hp9 (by decide)
  have hx8_10 : q10.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans hx8_7))
  obtain ⟨q11, rq11, hp11, hm11, hx7_11, hr11⟩ := step_ld_word (i := 10) (fetch_of_slice hsl (k := 24) (by decide) hp10) hp10 ctx.hm.hdesc (by decide) (by decide) hx8_10 (by decide)
  obtain ⟨q11b, rq11b, hp11b, hm11b, hx7_11b, hr11b⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp11) hp11 (by decide)
  obtain ⟨q12, rq12, hp12, hm12, hx6_12, hr12⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hp11b) hp11b (by decide)
  obtain ⟨q13, rq13, hp13, hm13, hx6_13, hr13⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hp12) hp12 (by decide)
  have hx8_13 : q13.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11b .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans hx8_10)))
  obtain ⟨q14, rq14, hp14, hm14, hx7_14, hr14⟩ := step_ld_word (i := 16) (fetch_of_slice hsl (k := 28) (by decide) hp13) hp13 ctx.hm.hdesc (by decide) (by decide) hx8_13 (by decide)
  obtain ⟨q15, rq15, hp15, hm15, hx21_15, hr15⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 29) (by decide) hp14) hp14 (by decide)
  have hm15_st : q15.mem = st.mem := hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11b.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))
  have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x21 → q15.getReg r = st.getReg r := fun r h5 h6 h7 h20 h21 =>
    (hr15 r h21).trans ((hr14 r h7).trans ((hr13 r h6).trans ((hr12 r h6).trans ((hr11b r h7).trans ((hr11 r h7).trans ((hr10 r h6).trans ((hr9 r h6).trans ((hr8 r h6).trans ((hr7 r h20).trans ((hr6 r h7).trans ((hr5 r h6).trans ((hr4 r h6).trans ((hr3 r h6).trans ((hr2 r h5).trans (hr1 r h5)))))))))))))))
  have hx5_a : q2.getReg .x5 = BitVec.ofNat 64 (c.a + s0_rel) := by
    rw [hx5_2, hx5_1, inv.desc_rdW ctx (by decide), ctx.hdesc.ha, hr1 .x19 (by decide), hs3, bv64_add]
  have hx20_7' : q7.getReg .x20 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D (c.a + s0_rel)) := by
    rw [hx20_7, hx7_6, show rdW q5 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hD_base, hr6 .x6 (by decide), hx6_5, hx6_4,
        hr3 .x5 (by decide), hx5_a, hx6_3, show rdW q2 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hLD, pm_mul_bv, pm_slli3 haD_lt, bv64_add]
  have hx21_15' : q15.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_inv c.n (c.a + s0_rel)) := by
    have hx5_8 : q8.getReg .x5 = BitVec.ofNat 64 (c.a + s0_rel) :=
      (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_a)))))
    rw [hx21_15, hx7_14, show rdW q13 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm13, hm12, hm11b, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hMU_base, hr14 .x6 (by decide), hx6_13, hx6_12,
        hr11b .x6 (by decide), hr11 .x6 (by decide), hx6_10, hx6_9, hx5_8, hx6_8,
        show rdW q7 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hn, hr9 .x5 (by decide), hx5_8, hx7_11b, hx7_11,
        show rdW q10 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
        inv.desc_rdW ctx (by decide), ctx.hdesc.hwinv, sext12_one, bv64_add, pm_mul_bv, bv64_add, pm_mul_bv, pm_slli3 haMU_lt, bv64_add]
  have r1_8 := ((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8
  have r9_15 := ((((((rq9.thenDo rq10).thenDo rq11).thenDo rq11b).thenDo rq12).thenDo rq13).thenDo rq14).thenDo rq15
  have hinv_s2 := inv.preserve ctx (MemExcept.of_mem_eq hm15_st (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
    (fun r hr _ _ _ h20 h21 => hkeep r (fullCalleeSaved_ne_temp hr).1 (fullCalleeSaved_ne_temp hr).2.1 (fullCalleeSaved_ne_temp hr).2.2.1 h20 h21)
  exact ⟨q15, r1_8.thenDo r9_15, by simpa only [Nat.add_assoc] using hp15, hm15_st, hinv_s2,
    (hkeep .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2,
    (hkeep .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3,
    (hr15 .x20 (by decide)).trans ((hr14 .x20 (by decide)).trans ((hr13 .x20 (by decide)).trans ((hr12 .x20 (by decide)).trans ((hr11b .x20 (by decide)).trans ((hr11 .x20 (by decide)).trans ((hr10 .x20 (by decide)).trans ((hr9 .x20 (by decide)).trans ((hr8 .x20 (by decide)).trans hx20_7')))))))),
    hx21_15'⟩

theorem db_stage1_trim_spec {regions image base c m s0 s1}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 s1)
    (hpc : s1.pc = pcAt (base + 14))
    (hs2 : s1.getReg .x18 = BitVec.ofNat 64 c.k)
    (hs3 : s1.getReg .x19 = BitVec.ofNat 64 0)
    (hDpos : c.enable_trim = 1 → ∀ i < c.k, 0 < getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D) :
    let logs : Nat → Nat := fun i => if i < c.k then intLog2BinSqSpec (getU s0 (dSubPtr m.D_base c.L_D c.a + 8 * c.L_D * i) c.L_D) else 0
    ∃ (s2 : State) (s0_rel : Nat),
      let k_out := c.k - s0_rel
      let a_act := c.a + s0_rel
      GuardedRunsLe regions image s1 s2 (34 + (40 + c.k * (716 + 7 * c.L_D))) (34 + (40 + c.k * (716 + 7 * c.L_D))) ∧
      s2.pc = pcAt (base + 44) ∧ DBInv c m s0 s2 ∧
      s0_rel < c.k ∧ (c.enable_trim = 0 → s0_rel = 0) ∧
      s2.getReg .x18 = BitVec.ofNat 64 k_out ∧ s2.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      s2.getReg .x20 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D a_act) ∧
      s2.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_inv c.n a_act) ∧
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
      db_stage1_ptrs ctx hinv2 ctx.hc.hk_pos (Nat.sub_zero c.k).symm hp2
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
    obtain ⟨t7, rt7, hp7, hm7, hx6_7, hr7⟩ := step_ld_word (i := 15) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 ctx.hm.hdesc (by decide) (by decide) hx8_6 (by decide)
    obtain ⟨t8, rt8, hp8, hm8, hx10_8, hr8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 (by decide)
    obtain ⟨t9, rt9, hp9, hm9, hx12_9, hr9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 (by decide)
    have hx8_9 : t9.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6))
    obtain ⟨t10, rt10, hp10, hm10, hx13_10, hr10⟩ := step_ld_word (i := 27) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 ctx.hm.hdesc (by decide) (by decide) hx8_9 (by decide)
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
    have hD_sub : BufOk regions (maskImage image (base + dbOffSel) dualSelectSuffixCode.length) (dSubPtr m.D_base c.L_D c.a) (c.k * c.L_D) false := dSub_buf ctx.hm.hD ctx.hc.hak_le_n
    have hlog_m : BufOk regions (maskImage image (base + dbOffSel) dualSelectSuffixCode.length) m.log_buf c.k true := ctx.hm.hlog h1
    have hsv_m : BufOk regions (maskImage image (base + dbOffSel) dualSelectSuffixCode.length) m.regSavePtr 8 true := ctx.work_sub_ok.2.1
    have hkd_pos : 0 < c.k * c.L_D := Nat.mul_pos ctx.hc.hk_pos ctx.hc.hLD_pos
    have hkd_le : (c.a + c.k) * c.L_D ≤ c.n * c.L_D := Nat.mul_le_mul_right c.L_D ctx.hc.hak_le_n
    have hdisj_DL : dSubPtr m.D_base c.L_D c.a + 8 * (c.k * c.L_D) ≤ m.log_buf ∨ m.log_buf + 8 * c.k ≤ dSubPtr m.D_base c.L_D c.a := by
      by_contra h; push Not at h; unfold dSubPtr at h
      have h1' : InRange (max m.log_buf (dSubPtr m.D_base c.L_D c.a)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_le; omega
      exact ctx.hm.hro_D _ h1' (Or.inl ⟨h1, by have := ctx.hc.hk_pos; unfold dSubPtr at *; omega, by have := ctx.hc.hk_pos; unfold dSubPtr at *; omega⟩)
    have hdisj_DS : dSubPtr m.D_base c.L_D c.a + 8 * (c.k * c.L_D) ≤ m.regSavePtr ∨ m.regSavePtr + 64 ≤ dSubPtr m.D_base c.L_D c.a := by
      by_contra h; push Not at h; unfold dSubPtr at h
      have h1' : InRange (max m.regSavePtr (dSubPtr m.D_base c.L_D c.a)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_le; omega
      exact ctx.hm.hro_D _ h1' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold DualBCompressMem.regSavePtr at h ⊢; unfold dSubPtr; omega, by unfold DualBCompressMem.regSavePtr at h ⊢; unfold dSubPtr DualBCompressCfg.workWords; omega⟩)))))))))
    have hdisj_LS : m.log_buf + 8 * c.k ≤ m.regSavePtr ∨ m.regSavePtr + 64 ≤ m.log_buf := by
      rcases ctx.hm.hdisj_log_w h1 with h | h <;> [left; right] <;> unfold DualBCompressMem.regSavePtr at * <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
    have hinv12 := inv.preserve ctx (MemExcept.of_mem_eq hm12_1 (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r hr h1' _ _ _ _ => (hr12 r h1').trans ((hr11 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.2).trans ((hr10 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.1).trans ((hr9 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hr8 r (fullCalleeSaved_ne_temp hr).2.2.2.1).trans ((hr7 r (fullCalleeSaved_ne_temp hr).2.1).trans ((hr6 r (fullCalleeSaved_ne_temp hr).1).trans ((hr5 r (fullCalleeSaved_ne_temp hr).1).trans ((hr4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans ((hr3 r (fullCalleeSaved_ne_temp hr).1).trans ((hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))))))))))))
    obtain ⟨u1, s0_rel, ru1_m, hpu1, hmem_u1, hcs_u1, hs0_lt, hx10_u1, hx11_u1, hmax_u1, _⟩ :=
      dualSelectSuffix_spec (ret := base + 26) (sliceAt_maskImage hsl_sel) hD_sub hlog_m hsv_m hdisj_DL hdisj_DS hdisj_LS
        ctx.hc.hk_pos (by have := ctx.hc.hLD_bound; omega) (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega)
        (ctx.hc.htrim_prod h1) (fun i hi => by rw [hD_t12 i hi]; exact hDpos h1 i hi)
        (db_base_lt ctx.hbase (by decide)) (db_base_add_lt ctx.hbase (by unfold dbOffSel; decide)) hp12 (by rw [hx1_12])
        (by rw [hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide), hr9 .x10 (by decide),
            hx10_8, hx6_7, show rdW t6 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1],
            inv.desc_rdW ctx (by decide), ctx.hdesc.hD_base, hr7 .x5 (by decide), hx5_6, hx5_5, hr4 .x5 (by decide), hx5_3,
            show rdW t2 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm2, hm1], inv.desc_rdW ctx (by decide), ctx.hdesc.ha,
            hx11_4, show rdW t3 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1], inv.desc_rdW ctx (by decide), ctx.hdesc.hLD,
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
        · right; right; right; right; right; right; right; right; right; unfold DualBCompressMem.regSavePtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
      (fun a ⟨h1', h2'⟩ ha => by
        rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rcases ctx.hm.hdisj_log_w h1 with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega
        · unfold DualBCompressMem.regSavePtr at h3; omega)
      (fun r hr _ _ _ _ _ => hfull_u1 r hr)
    have hpu1' : u1.pc = pcAt (base + 14 + 12) := by simpa only [Nat.add_assoc] using hpu1
    obtain ⟨v1, rv1, hpv1, hmv1, hx19_v1, hrv1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpu1') hpu1' (by decide)
    obtain ⟨v2, rv2, hpv2, hmv2, hx18_v2, hrv2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hpv1) hpv1 (by decide)
    have hinv_v2 := hinv_u1.preserve ctx (MemExcept.of_mem_eq (hmv2.trans hmv1) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h)
      (fun r _ _ h18 h19 _ _ => (hrv2 r h18).trans (hrv1 r h19))
    obtain ⟨s2, rpt, hps2, _, hinv_s2, hs2', hs3', hs4', hs5'⟩ :=
      db_stage1_ptrs ctx hinv_v2 hs0_lt rfl (by simpa only [Nat.add_assoc] using hpv2)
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

theorem db_stage2_cap_spec {regions image base c m s0 s2 s0_rel}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 s2)
    (hs0_lt : s0_rel < c.k) (hpc : s2.pc = pcAt (base + 44))
    (hs2 : s2.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s2.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hs4 : s2.getReg .x20 = BitVec.ofNat 64 (dSubPtr m.D_base c.L_D (c.a + s0_rel)))
    (hs5 : s2.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_inv c.n (c.a + s0_rel))) :
    let k_out := c.k - s0_rel
    let a_act := c.a + s0_rel
    let d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D a_act else m.d_cap_buf
    ∃ s3 : State,
      GuardedRunsLe regions image s2 s3
        (14 + (3 + 8 * (k_out * c.L_D)) + (5 + k_out * (17 + 18 * c.L_D)))
        (14 + (3 + 8 * (k_out * c.L_D)) + (5 + k_out * (17 + 18 * c.L_D))) ∧
      s3.pc = pcAt (base + 57) ∧ DBInv c m s0 s3 ∧
      s3.getReg .x18 = BitVec.ofNat 64 k_out ∧ s3.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      s3.getReg .x20 = BitVec.ofNat 64 d_use ∧
      s3.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_inv c.n a_act) ∧
      (∀ i < k_out, getU s3 (d_use + 8 * (i * c.L_D)) c.L_D =
        if c.enable_cap = 0 then getU s0 (dSubPtr m.D_base c.L_D a_act + 8 * (i * c.L_D)) c.L_D
        else min (getU s0 (dSubPtr m.D_base c.L_D a_act + 8 * (i * c.L_D)) c.L_D) (getU s0 m.tau_sq_ptr c.L_D)) := by
  dsimp only; have hsl := ctx.sl_b2; set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  have hpc0 : s2.pc = pcAt (base + 44 + 0) := hpc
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
    obtain ⟨t3, rt3, hp3, hm3, hx10_3, hr3⟩ := step_ld_word (i := 19) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hdesc (by decide) (by decide) hx8_2 (by decide)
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
      have h1' : InRange (max m.d_cap_buf (dSubPtr m.D_base c.L_D a_act)) m.D_base (m.D_base + 8 * (c.n * c.L_D)) := by unfold dSubPtr InRange; rw [Nat.add_mul] at hkd_n; omega
      exact ctx.hm.hro_D _ h1' (Or.inr (Or.inl ⟨hc1, by unfold dSubPtr; omega, by unfold dSubPtr; omega⟩))
    have hsl_cp := ctx.sl_sub.2.1
    have hdcap_m : BufOk regions (maskImage image (base + dbOffCopy) biCopyCode.length) m.d_cap_buf (k_out * c.L_D) true := (ctx.hm.hdcap hc1).sub (off := 0) (by omega)
    have hD_m : BufOk regions (maskImage image (base + dbOffCopy) biCopyCode.length) (dSubPtr m.D_base c.L_D a_act) (k_out * c.L_D) false := dSub_trim_buf ctx.hm.hD ctx.hc.hak_le_n hs0_lt
    have hkLD_lt : k_out * c.L_D < 2 ^ 61 := by
      have := Nat.mul_le_mul (show k_out ≤ 2 ^ 15 by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega) (show c.L_D ≤ 2 ^ 12 by have := ctx.hc.hLD_bound; omega); omega
    obtain ⟨u1, ru1_m, hpu1, hnt_u1, hmem_u1, hcp_u1⟩ :=
      biCopy_spec (ret := base + 51) (sliceAt_maskImage hsl_cp) hdcap_m hD_m (Or.inr hdisj_cD) hkLD_lt (db_base_lt ctx.hbase (by decide)) hp7 (by rw [hx1_7])
        ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans (hx10_3.trans ((by unfold rdW MachineState.getMem; rw [hm2, hm1] : rdW t2 _ = rdW s2 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hdcap_buf)))))))
        ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans (hx11_4.trans ((hr3 .x20 (by decide)).trans ((hr2 .x20).trans ((hr1 .x20 (by decide)).trans hs4)))))))
        (by rw [hr7 .x12 (by decide), hx12_6, hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18, hr1 .x18 (by decide), hs2, hx5_5,
            show rdW t4 _ = rdW s2 _ by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1], inv.desc_rdW ctx (by decide), ctx.hdesc.hLD, pm_mul_bv])
    obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_cp biCopyCode_preservesSp ru1_m
      (fun r hr => hnt_u1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
    have hinv_u1 := inv.preserve ctx ((MemExcept.of_mem_eq hm7_2 _).trans (MemExcept.of_memOnlyIn (P := fun a => InRange a m.d_cap_buf (m.d_cap_buf + 8 * (k_out * c.L_D))) hmem_u1 (fun _ h1' h2' => ⟨h1', h2'⟩)))
      (fun a ⟨h1', h2'⟩ => Or.inr (Or.inl ⟨hc1, h1', by omega⟩))
      (fun a ⟨h1', h2'⟩ ⟨h3, h4⟩ => by rcases ctx.hm.hdisj_dcap_w hc1 with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega)
      (fun r hr h1' _ _ _ _ => (hfull_u1 r hr).trans ((hr7 r h1').trans ((hr6 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hr5 r (fullCalleeSaved_ne_temp hr).1).trans ((hr4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans ((hr3 r (fullCalleeSaved_ne_temp hr).2.2.2.1).trans ((hr2 r).trans (hr1 r (fullCalleeSaved_ne_temp hr).1))))))))
    have hpu1' : u1.pc = pcAt (base + 44 + 7) := by simpa only [Nat.add_assoc] using hpu1
    obtain ⟨q1, rq1, hpq1, hmq1, hx20_q1, hrq1⟩ := step_ld_word (i := 19) (fetch_of_slice hsl (k := 7) (by decide) hpu1') hpu1' ctx.hm.hdesc (by decide) (by decide) hinv_u1.hs0 (by decide)
    obtain ⟨q2, rq2, hpq2, hmq2, hx10_q2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpq1) hpq1 (by decide)
    obtain ⟨q3, rq3, hpq3, hmq3, hx11_q3, hrq3⟩ := step_ld_word (i := 17) (fetch_of_slice hsl (k := 9) (by decide) hpq2) hpq2 ctx.hm.hdesc (by decide) (by decide) ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hinv_u1.hs0)) (by decide)
    obtain ⟨q4, rq4, hpq4, hmq4, hx12_q4, hrq4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hpq3) hpq3 (by decide)
    obtain ⟨q5, rq5, hpq5, hmq5, hx13_q5, hrq5⟩ := step_ld_word (i := 6) (fetch_of_slice hsl (k := 11) (by decide) hpq4) hpq4 ctx.hm.hdesc (by decide) (by decide) ((hrq4 .x8 (by decide)).trans ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hinv_u1.hs0)))) (by decide)
    obtain ⟨q6, rq6, hpq6, hmq6, hx1_q6, hrq6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpq5) hpq5 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    have hmq6_u1 : q6.mem = u1.mem := hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))
    have hdisj_ctau : m.d_cap_buf + 8 * (k_out * c.L_D) ≤ m.tau_sq_ptr ∨ m.tau_sq_ptr + 8 * c.L_D ≤ m.d_cap_buf := by
      by_contra h; push Not at h
      exact ctx.hm.hro_tau hc1 (max m.d_cap_buf m.tau_sq_ptr) ⟨by have := ctx.hc.hLD_pos; omega, by have := ctx.hc.hLD_pos; omega⟩ (Or.inr (Or.inl ⟨hc1, by omega, by omega⟩))
    have hsl_cap := ctx.sl_sub.2.2.1
    have hdcap_c : BufOk regions (maskImage image (base + dbOffCap) dualCapClampCode.length) m.d_cap_buf (k_out * c.L_D) true := (ctx.hm.hdcap hc1).sub (off := 0) (by omega)
    have htau_c : BufOk regions (maskImage image (base + dbOffCap) dualCapClampCode.length) m.tau_sq_ptr c.L_D false := ctx.hm.htau hc1
    have hx18_u1 : u1.getReg .x18 = BitVec.ofNat 64 k_out :=
      (hfull_u1 .x18 (Or.inr (by decide))).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hs2)))))))
    have hx20_q1' : q1.getReg .x20 = BitVec.ofNat 64 m.d_cap_buf := hx20_q1.trans ((hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hdcap_buf)
    obtain ⟨s3, rs3_m, hps3, hcs3, hmem3, hcap_s3⟩ :=
      dualCapClamp_spec (ret := base + 57) (sliceAt_maskImage hsl_cap) hdcap_c htau_c hdisj_ctau
        (by have := ctx.hc.hak_le_n; have := ctx.hc.hn_bound; omega) (by have := ctx.hc.hLD_bound; omega)
        (db_base_lt ctx.hbase (by decide)) hpq6 (by rw [hx1_q6])
        ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans (hx10_q2.trans hx20_q1')))))
        ((hrq6 .x11 (by decide)).trans ((hrq5 .x11 (by decide)).trans ((hrq4 .x11 (by decide)).trans (hx11_q3.trans ((by unfold rdW MachineState.getMem; rw [hmq2, hmq1] : rdW q2 _ = rdW u1 _).trans ((hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.htau_ptr))))))
        ((hrq6 .x12 (by decide)).trans ((hrq5 .x12 (by decide)).trans (hx12_q4.trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans hx18_u1))))))
        ((hrq6 .x13 (by decide)).trans (hx13_q5.trans ((by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1] : rdW q4 _ = rdW u1 _).trans ((hinv_u1.desc_rdW ctx (by decide)).trans ctx.hdesc.hLD))))
    obtain ⟨rs3, hfull3⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_cap dualCapClampCode_preservesSp rs3_m hcs3
    have hinv_s3 := hinv_u1.preserve ctx ((MemExcept.of_mem_eq hmq6_u1 _).trans (MemExcept.of_memOnlyIn (P := fun a => InRange a m.d_cap_buf (m.d_cap_buf + 8 * (k_out * c.L_D))) hmem3 (fun _ h1' h2' => ⟨h1', h2'⟩)))
      (fun a ⟨h1', h2'⟩ => Or.inr (Or.inl ⟨hc1, h1', by omega⟩))
      (fun a ⟨h1', h2'⟩ ⟨h3, h4⟩ => by rcases ctx.hm.hdisj_dcap_w hc1 with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega)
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
    have hci := hcap_s3 i hi; rw [show 8 * c.L_D * i = 8 * (i * c.L_D) by ring] at hci; rw [hci]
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
      getU_congr fun w hw => by rw [show rdW q6 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmq6_u1]]; exact hinv_u1.tau_rdW ctx hc1 hw
    rw [hcopy_i, htau_q6]

private theorem halfWordsFor_mono {a b : Nat} (h : a ≤ b) : halfWordsFor a ≤ halfWordsFor b := by
  unfold halfWordsFor; omega

private theorem colUpperCount_mono {a b : Nat} (h : a ≤ b) : colUpperCount a ≤ colUpperCount b := by
  unfold colUpperCount
  have : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  omega

private theorem db_stage3_wtu_ok {regions image base c m s0 s0_rel}
    (ctx : DBCtx regions image base c m s0) (hs0_lt : s0_rel < c.k) :
    let k_out := c.k - s0_rel
    let wc := c.wtuCfg k_out
    let wm : WtuMem := { desc_ptr := m.subDescPtr, W_ptr := m.W_buf, T_ptr := m.T_buf, U_ptr := m.U_buf, scratch_ptr := m.subScrPtr }
    wm.Ok regions (maskImage image (base + dbOffWtu) dualWtuSolveCode.length) wc := by
  dsimp only; set k_out := c.k - s0_rel
  have hkt : k_out ≤ c.k := by omega
  have hkk : k_out * k_out * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (Nat.mul_le_mul hkt hkt)
  have huc : colUpperCount k_out ≤ colUpperCount c.k := colUpperCount_mono hkt
  have hhw : halfWordsFor (colUpperCount k_out) ≤ halfWordsFor (colUpperCount c.k) := halfWordsFor_mono huc
  have hscr_le : (c.wtuCfg k_out).scratchWords ≤ c.subScratchWords := le_max_left _ _
  have ⟨hsd, _, hscr⟩ := ctx.work_sub_ok
  refine ⟨hsd.toRead.sub (off := 0) (n := 6) (by decide),
    ctx.hm.hW.toRead.sub (off := 0) (by dsimp only [DualBCompressCfg.wtuCfg, WtuCfg.L_inv]; unfold DualBCompressCfg.L_inv at hkk ⊢; omega),
    ctx.hm.hT.sub (off := 0) (by dsimp only [DualBCompressCfg.wtuCfg, WtuCfg.L_inv]; unfold DualBCompressCfg.L_inv at hkk ⊢; omega),
    ⟨ctx.hm.hU.1, by dsimp only [DualBCompressCfg.wtuCfg]; have := ctx.hm.hU.2.1; omega, fun i hi => ctx.hm.hU.2.2 i (lt_of_lt_of_le hi huc)⟩,
    hscr.sub (off := 0) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [DualBCompressCfg.wtuCfg, WtuCfg.L_inv]; unfold DisjointBuf DualBCompressMem.subDescPtr; unfold DualBCompressCfg.L_inv at hkk
    rcases ctx.hm.hdisj_T_w with h | h <;> [right; left] <;> (try unfold DualBCompressCfg.workWords at h) <;> (try unfold DualBCompressCfg.L_inv at h) <;> omega
  · dsimp only [DualBCompressCfg.wtuCfg]; unfold DisjointBuf DualBCompressMem.subDescPtr
    rcases ctx.hm.hdisj_U_w with h | h <;> [right; left] <;> (try unfold DualBCompressCfg.workWords at h) <;> omega
  · dsimp only; left; unfold DualBCompressMem.subDescPtr DualBCompressMem.subScrPtr; omega
  · dsimp only [DualBCompressCfg.wtuCfg, WtuCfg.L_inv]; unfold DisjointBuf; unfold DualBCompressCfg.L_inv at hkk
    rcases ctx.hm.hdisj_W_T with h | h <;> [left; right] <;> unfold DualBCompressCfg.L_inv at h <;> omega
  · dsimp only [DualBCompressCfg.wtuCfg, WtuCfg.L_inv]; unfold DisjointBuf; unfold DualBCompressCfg.L_inv at hkk
    rcases ctx.hm.hdisj_W_U with h | h <;> [left; right] <;> (try unfold DualBCompressCfg.L_inv at h) <;> omega
  · dsimp only [DualBCompressCfg.wtuCfg, WtuCfg.L_inv] at hscr_le ⊢; unfold DisjointBuf DualBCompressMem.subScrPtr; unfold DualBCompressCfg.L_inv at hkk
    rcases ctx.hm.hdisj_W_w with h | h <;> [left; right] <;> (try unfold DualBCompressCfg.workWords at h) <;> (try unfold DualBCompressCfg.L_inv at h) <;> omega
  · dsimp only [DualBCompressCfg.wtuCfg, WtuCfg.L_inv]; unfold DisjointBuf; unfold DualBCompressCfg.L_inv at hkk
    rcases ctx.hm.hdisj_T_U with h | h <;> [left; right] <;> (try unfold DualBCompressCfg.L_inv at h) <;> omega
  · dsimp only [DualBCompressCfg.wtuCfg, WtuCfg.L_inv] at hscr_le ⊢; unfold DisjointBuf DualBCompressMem.subScrPtr; unfold DualBCompressCfg.L_inv at hkk
    rcases ctx.hm.hdisj_T_w with h | h <;> [left; right] <;> (try unfold DualBCompressCfg.workWords at h) <;> (try unfold DualBCompressCfg.L_inv at h) <;> omega
  · dsimp only [DualBCompressCfg.wtuCfg] at hscr_le ⊢; unfold DisjointBuf DualBCompressMem.subScrPtr
    rcases ctx.hm.hdisj_U_w with h | h <;> [left; right] <;> (try unfold DualBCompressCfg.workWords at h) <;> omega

/-- Reference Mode B reversed upper-triangular matrix `W_fp[i, j] = MU[a_act + k_out - 1 - j, a_act + k_out - 1 - i]`. -/
def dualBRefW (c : DualBCompressCfg) (m : DualBCompressMem) (s0 : State) (s0_rel i j : Nat) : Int :=
  let k_out := c.k - s0_rel
  getS s0 (muSubPtr m.MU_base c.L_inv c.n (c.a + s0_rel) + 8 * (((k_out - 1 - j) * c.n + (k_out - 1 - i)) * c.L_inv)) c.L_inv

private theorem wtuPairRef_congr {w_inv k : Nat} {W₁ W₂ : Nat → Nat → Int}
    (hW : ∀ r col, r < col → col < k → W₁ r col = W₂ r col)
    {r col : Nat} (hrc : r ≤ col) (hcol : col < k) :
    wtuPairRef w_inv W₁ r col = wtuPairRef w_inv W₂ r col := by
  have hrec : ∀ d, ∀ r col, col - r = d → r ≤ col → col < k → wtuPairRef w_inv W₁ r col = wtuPairRef w_inv W₂ r col := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r col hd hrc hcol
      by_cases heq : r = col
      · subst heq; rw [wtuPairRef_diag, wtuPairRef_diag]
      · have hlt : r < col := by omega
        rw [wtuPairRef, wtuPairRef]; simp only [heq, hlt, ↓reduceIte]
        have hsum : (∑ l ∈ (Finset.Icc (r + 1) col).attach, W₁ r l.1 * (wtuPairRef w_inv W₁ l.1 col).1) =
            ∑ l ∈ (Finset.Icc (r + 1) col).attach, W₂ r l.1 * (wtuPairRef w_inv W₂ l.1 col).1 :=
          Finset.sum_congr rfl fun l _ => by
            have hl := Finset.mem_Icc.mp l.2
            rw [hW r l.1 (by omega) (by omega), ih (col - l.1) (by omega) l.1 col rfl hl.2 hcol]
        rw [hsum]
  exact hrec (col - r) r col rfl hrc hcol

theorem db_stage3_rev_wtu_spec {regions image base c m s0 s3 s0_rel}
    (ctx : DBCtx regions image base c m s0) (inv : DBInv c m s0 s3)
    (hs0_lt : s0_rel < c.k) (hpc : s3.pc = pcAt (base + 57))
    (hs2 : s3.getReg .x18 = BitVec.ofNat 64 (c.k - s0_rel))
    (hs3 : s3.getReg .x19 = BitVec.ofNat 64 s0_rel)
    (hs4 : s3.getReg .x20 = BitVec.ofNat 64 (if c.enable_cap = 0 then dSubPtr m.D_base c.L_D (c.a + s0_rel) else m.d_cap_buf))
    (hs5 : s3.getReg .x21 = BitVec.ofNat 64 (muSubPtr m.MU_base c.L_inv c.n (c.a + s0_rel)))
    (hW_bnd : ∀ r col, r < col → col < c.k - s0_rel →
      -(2 ^ (64 * c.w_inv - 1) : Int) ≤ dualBRefW c m s0 s0_rel r col ∧
      dualBRefW c m s0 s0_rel r col ≤ (2 ^ (64 * c.w_inv - 1) : Int)) :
    let k_out := c.k - s0_rel
    let a_act := c.a + s0_rel
    let d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D a_act else m.d_cap_buf
    ∃ s4 : State,
      GuardedRunsLe regions image s3 s4
        (20 + reverseWStridedCyc k_out c.L_inv + wtuTotalCyc (c.wtuCfg k_out))
        (20 + reverseWStridedCyc k_out c.L_inv + wtuTotalCyc (c.wtuCfg k_out)) ∧
      s4.pc = pcAt (base + 77) ∧ DBInv c m s0 s4 ∧
      s4.getReg .x18 = BitVec.ofNat 64 k_out ∧ s4.getReg .x19 = BitVec.ofNat 64 s0_rel ∧
      s4.getReg .x20 = BitVec.ofNat 64 d_use ∧
      (∀ i < k_out, getU s4 (d_use + 8 * (i * c.L_D)) c.L_D = getU s3 (d_use + 8 * (i * c.L_D)) c.L_D) ∧
      (∀ i j, i ≤ j → j < k_out → getS s4 (m.T_buf + 8 * ((i * k_out + j) * c.L_inv)) c.L_inv = wtuTRef c.w_inv (dualBRefW c m s0 s0_rel) i j) ∧
      readUnitUpperH16Mat s4 m.U_buf k_out = Matrix.of fun i j => wtuURef c.w_inv (dualBRefW c m s0 s0_rel) i.val j.val := by
  dsimp only; have hsl := ctx.sl_b3
  set k_out := c.k - s0_rel; set a_act := c.a + s0_rel
  set d_use := if c.enable_cap = 0 then dSubPtr m.D_base c.L_D a_act else m.d_cap_buf
  have hk1 : 1 ≤ k_out := by omega
  have hkt : k_out ≤ c.k := by omega
  have hpc0 : s3.pc = pcAt (base + 57 + 0) := hpc
  -- Part A: `dualReverseWStridedCode` (`57..63`)
  obtain ⟨t1, rt1, hp1, hm1, hx10_1, hr1⟩ := step_ld_word (i := 20) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hm.hdesc (by decide) (by decide) inv.hs0 (by decide)
  obtain ⟨t2, rt2, hp2, hm2, hx11_2, hr2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx12_3, hr3⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hm.hdesc (by decide) (by decide) ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)) (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx13_4, hr4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx14_5, hr5⟩ := step_ld_word (i := 10) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 ctx.hm.hdesc (by decide) (by decide) ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)))) (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx14_6, hr6⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (by decide)
  obtain ⟨t7, rt7, hp7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm7_3 : t7.mem = s3.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hkk_inv : k_out * k_out * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (Nat.mul_le_mul hkt hkt)
  have hspan_le : (a_act * c.n + a_act) * c.L_inv + stridedSpan k_out c.n * c.L_inv ≤ c.n * c.n * c.L_inv := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_inv (stridedSpan_window_le hk1 (by have := ctx.hc.hak_le_n; omega))
  have hdisj_WMU : m.W_buf + 8 * (k_out * k_out * c.L_inv) ≤ muSubPtr m.MU_base c.L_inv c.n a_act ∨
      muSubPtr m.MU_base c.L_inv c.n a_act + 8 * (stridedSpan k_out c.n * c.L_inv) ≤ m.W_buf := by
    by_contra h; push Not at h; unfold muSubPtr at h
    have hpos_W : 0 < k_out * k_out * c.L_inv := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by unfold DualBCompressCfg.L_inv; omega)
    have hpos_hi : 0 < stridedSpan k_out c.n * c.L_inv := Nat.mul_pos (by have := stridedSpan_entry_le (row_stride := c.n) (show 0 < k_out by omega) (show 0 < k_out by omega); omega) (by unfold DualBCompressCfg.L_inv; omega)
    have h1' : InRange (max m.W_buf (muSubPtr m.MU_base c.L_inv c.n a_act)) m.MU_base (m.MU_base + 8 * (c.n * c.n * c.L_inv)) := by unfold muSubPtr InRange; omega
    exact ctx.hm.hro_MU _ h1' (Or.inr (Or.inr (Or.inl ⟨by unfold muSubPtr; omega, by unfold muSubPtr; omega⟩)))
  have hsl_rev := ctx.sl_sub.2.2.2.1
  have hW_sub : BufOk regions image m.W_buf (k_out * k_out * c.L_inv) true := ctx.hm.hW.sub (off := 0) (by omega)
  obtain ⟨u1, ru1, hpu1, hfull_u1, hmem_u1, hW_u1⟩ :=
    dualReverseWStrided_spec (retPC := pcAt (base + 64)) hsl_rev hW_sub
      (muSub_trim_buf ctx.hm.hMU ctx.hc.hak_le_n hs0_lt) hdisj_WMU
      hk1 (by have := ctx.hc.hak_le_n; omega) (by have := ctx.hc.hn_bound; omega)
      (by unfold DualBCompressCfg.L_inv; omega) (by have := ctx.hc.hL_sum; omega) (pcAt_aligned4 _)
      hp7 (by rw [hx1_7])
      ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans (hx10_1.trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hW_buf))))))))
      ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans (hx11_2.trans ((hr1 .x21 (by decide)).trans hs5)))))))
      ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans (hx12_3.trans ((by unfold rdW MachineState.getMem; rw [hm2, hm1] : rdW t2 _ = rdW s3 _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.hn)))))))
      ((hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans (hx13_4.trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hs2)))))))
      (by rw [hr7 .x14 (by decide), hx14_6, hx14_5, show rdW t4 _ = rdW s3 _ by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1], inv.desc_rdW ctx (by decide), ctx.hdesc.hwinv, sext12_one, bv64_add])
  have hinv_u1 := inv.preserve ctx ((MemExcept.of_mem_eq hm7_3 _).trans (MemExcept.of_memOnlyIn (P := fun a => InRange a m.W_buf (m.W_buf + 8 * (k_out * k_out * c.L_inv))) hmem_u1 (fun _ h1' h2' => ⟨h1', h2'⟩)))
    (fun a ⟨h1', h2'⟩ => Or.inr (Or.inr (Or.inl ⟨h1', by omega⟩)))
    (fun a ⟨h1', h2'⟩ ⟨h3, h4⟩ => by rcases ctx.hm.hdisj_W_w with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega)
    (fun r hr h1' _ _ _ _ => (hfull_u1 r hr).trans ((hr7 r h1').trans ((hr6 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.2).trans ((hr5 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.2).trans ((hr4 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.2.1).trans ((hr3 r (fullCalleeSaved_ne_temp hr).2.2.2.2.2.1).trans ((hr2 r (fullCalleeSaved_ne_temp hr).2.2.2.2.1).trans (hr1 r (fullCalleeSaved_ne_temp hr).2.2.2.1))))))))
  have hkeep_u1 : ∀ r, r = .x18 ∨ r = .x19 ∨ r = .x20 → u1.getReg r = s3.getReg r := fun r hr => by
    rcases hr with rfl | rfl | rfl <;>
      exact (hfull_u1 _ (Or.inr (by decide))).trans ((hr7 _ (by decide)).trans ((hr6 _ (by decide)).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans (hr1 _ (by decide))))))))
  -- Part B: build 6-dword `WtuMem` at `subDescPtr` (`64..76`) & call `dualWtuSolveCode`
  have hpu1' : u1.pc = pcAt (base + 57 + 7) := by simpa only [Nat.add_assoc] using hpu1
  obtain ⟨q0, rq0, hpq0, hw0, hf0, hrq0, hinv0⟩ := db_sd_sub ctx hinv_u1 (dstIdx := 0) (fetch_of_slice hsl (k := 7) (by decide) hpu1') hpu1' (by decide)
  obtain ⟨q1, rq1, hpq1, hw1, _, hf1, hrq1, hinv1⟩ := db_copy_desc_to_sub ctx hinv0 hsl (off := 8) (srcIdx := 10) (dstIdx := 1) (fetch_of_slice hsl (k := 8) (by decide) hpq0) (fun u hu => fetch_of_slice hsl (k := 9) (by decide) hu) hpq0 (by decide) (by decide)
  obtain ⟨q2, rq2, hpq2, hw2, _, hf2, hrq2, hinv2⟩ := db_copy_desc_to_sub ctx hinv1 hsl (off := 10) (srcIdx := 20) (dstIdx := 2) (fetch_of_slice hsl (k := 10) (by decide) hpq1) (fun u hu => fetch_of_slice hsl (k := 11) (by decide) hu) hpq1 (by decide) (by decide)
  obtain ⟨q3, rq3, hpq3, hw3, _, hf3, hrq3, hinv3⟩ := db_copy_desc_to_sub ctx hinv2 hsl (off := 12) (srcIdx := 21) (dstIdx := 3) (fetch_of_slice hsl (k := 12) (by decide) hpq2) (fun u hu => fetch_of_slice hsl (k := 13) (by decide) hu) hpq2 (by decide) (by decide)
  obtain ⟨q4, rq4, hpq4, hw4, _, hf4, hrq4, hinv4⟩ := db_copy_desc_to_sub ctx hinv3 hsl (off := 14) (srcIdx := 22) (dstIdx := 4) (fetch_of_slice hsl (k := 14) (by decide) hpq3) (fun u hu => fetch_of_slice hsl (k := 15) (by decide) hu) hpq3 (by decide) (by decide)
  obtain ⟨q5a, rq5a, hpq5a, hmq5a, hx5_5a, hrq5a⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpq4) hpq4 (by decide)
  have hinv5a := hinv4.preserve ctx (MemExcept.of_mem_eq hmq5a (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr _ _ _ _ _ => hrq5a r (fullCalleeSaved_ne_temp hr).1)
  obtain ⟨q5, rq5b, hpq5, hw5, hf5, hrq5b, hinv5⟩ := db_sd_sub ctx hinv5a (dstIdx := 5) (fetch_of_slice hsl (k := 17) (by decide) (by simpa only [Nat.add_assoc] using hpq5a)) (by simpa only [Nat.add_assoc] using hpq5a) (by decide)
  obtain ⟨q6, rq6, hpq6, hmq6, hx10_6, hrq6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hpq5) hpq5 (by decide)
  obtain ⟨q7, rq7, hpq7, hmq7, hx1_7, hrq7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hpq6) hpq6 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hinv7 := hinv5.preserve ctx (MemExcept.of_mem_eq (hmq7.trans hmq6) (fun _ => False)) (fun _ h => False.elim h) (fun _ _ h => h) (fun r hr h1' _ _ _ _ => (hrq7 r h1').trans (hrq6 r (fullCalleeSaved_ne_temp hr).2.2.2.1))
  let wc := c.wtuCfg k_out
  let wm : WtuMem := { desc_ptr := m.subDescPtr, W_ptr := m.W_buf, T_ptr := m.T_buf, U_ptr := m.U_buf, scratch_ptr := m.subScrPtr }
  have hwm_ok : wm.Ok regions (maskImage image (base + dbOffWtu) dualWtuSolveCode.length) wc :=
    db_stage3_wtu_ok ctx hs0_lt
  have hlt64 := ctx.work_sub_ok.1.lt_pow64
  have hwm_desc : wm.DescMatches wc q7 := by
    have hmeq : ∀ a, rdW q7 a = rdW q5 a := fun a => by unfold rdW MachineState.getMem; rw [hmq7, hmq6]
    have hmeq5 : ∀ a, rdW q5a a = rdW q4 a := fun a => by unfold rdW MachineState.getMem; rw [hmq5a]
    unfold WtuMem.DescMatches; dsimp only [wc, wm, DualBCompressCfg.wtuCfg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmeq, hf5 _ (by omega) (by omega), hmeq5, hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), show m.subDescPtr + 0 = m.subDescPtr + 8 * 0 by omega, hw0, hkeep_u1 .x18 (Or.inl rfl), hs2]
    · rw [hmeq, hf5 _ (by omega) (by omega), hmeq5, hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.subDescPtr + 8 = m.subDescPtr + 8 * 1 by omega, hw1]; exact ctx.hdesc.hwinv
    · rw [hmeq, hf5 _ (by omega) (by omega), hmeq5, hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.subDescPtr + 16 = m.subDescPtr + 8 * 2 by omega, hw2]; exact ctx.hdesc.hW_buf
    · rw [hmeq, hf5 _ (by omega) (by omega), hmeq5, hf4 _ (by omega) (by omega), show m.subDescPtr + 24 = m.subDescPtr + 8 * 3 by omega, hw3]; exact ctx.hdesc.hT_buf
    · rw [hmeq, hf5 _ (by omega) (by omega), hmeq5, show m.subDescPtr + 32 = m.subDescPtr + 8 * 4 by omega, hw4]; exact ctx.hdesc.hU_buf
    · rw [hmeq, show m.subDescPtr + 40 = m.subDescPtr + 8 * 5 by omega, hw5, hx5_5a, hinv4.hs1, da_sext12_256, bv64_add]
  have hmem_q7_u1 : MemOnlyIn u1 q7 m.subDescPtr (m.subDescPtr + 48) := fun a ha hd => by
    have hnw : ∀ j < 6, a ≠ m.subDescPtr + 8 * j := fun j hj heq => by omega
    rw [show rdW q7 a = rdW q5 a by unfold rdW MachineState.getMem; rw [hmq7, hmq6],
        hf5 a ha (hnw 5 (by decide)), show rdW q5a a = rdW q4 a by unfold rdW MachineState.getMem; rw [hmq5a],
        hf4 a ha (hnw 4 (by decide)), hf3 a ha (hnw 3 (by decide)), hf2 a ha (hnw 2 (by decide)),
        hf1 a ha (hnw 1 (by decide)), hf0 a ha (hnw 0 (by decide))]
  have hW_q7 : ∀ r col, r < col → col < k_out → getS q7 (wm.wEntry wc r col) wc.L_inv = dualBRefW c m s0 s0_rel r col := fun r col hrc hcol => by
    have h1 : (r + 1) * k_out ≤ k_out * k_out := Nat.mul_le_mul_right k_out (by omega); rw [Nat.succ_mul] at h1
    have h2 : (r * k_out + col + 1) * c.L_inv ≤ c.k * c.k * c.L_inv := Nat.mul_le_mul_right c.L_inv (by have := Nat.mul_le_mul hkt hkt; omega); rw [Nat.succ_mul] at h2
    have h_eq : getS q7 (wm.wEntry wc r col) wc.L_inv = getS u1 (m.W_buf + 8 * ((r * k_out + col) * c.L_inv)) c.L_inv :=
      getS_congr_ptr fun w hw => by
        dsimp only [WtuMem.wEntry, wm, wc, DualBCompressCfg.wtuCfg, WtuCfg.L_inv] at hw ⊢
        exact hmem_q7_u1.rdW_eq (by have := ctx.hm.hW.lt_pow64; unfold DualBCompressCfg.L_inv at *; omega) (by
          rcases ctx.hm.hdisj_W_w with hd | hd <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at hd) <;> unfold DualBCompressCfg.L_inv at * <;> omega)
    rw [h_eq, hW_u1 r (by omega) col hcol hrc]
    refine getS_congr_ptr fun w hw => ?_
    rw [show rdW t7 _ = rdW s3 _ by unfold rdW MachineState.getMem; rw [hm7_3],
        muSub_rev_entry_eq m.MU_base c.L_inv c.n a_act k_out r col (by omega) hcol,
        show m.MU_base + 8 * (((a_act + k_out - 1 - col) * c.n + (a_act + k_out - 1 - r)) * c.L_inv) + 8 * w =
          m.MU_base + 8 * (((a_act + k_out - 1 - col) * c.n + (a_act + k_out - 1 - r)) * c.L_inv + w) by omega]
    have hlt : ((a_act + k_out - 1 - col) * c.n + (a_act + k_out - 1 - r)) * c.L_inv + w < c.n * c.n * c.L_inv := by
      have h3 : (a_act + k_out - 1 - col + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right c.n (by have := ctx.hc.hak_le_n; omega); rw [Nat.succ_mul] at h3
      have h4 : ((a_act + k_out - 1 - col) * c.n + (a_act + k_out - 1 - r) + 1) * c.L_inv ≤ c.n * c.n * c.L_inv := Nat.mul_le_mul_right c.L_inv (by have := ctx.hc.hak_le_n; omega); rw [Nat.succ_mul] at h4; omega
    exact inv.mu_rdW ctx hlt
  have hsl_wtu := ctx.sl_sub.2.2.2.2.1
  obtain ⟨s4, rs4_m, hps4, hcs4, hmod4, hT_s4, hU_s4⟩ :=
    dualWtuSolve_spec (ret := base + 77) (sliceAt_maskImage hsl_wtu) (ctx.hc.wtu_valid hk1 hkt) hwm_ok hwm_desc
      (by rw [dualWtuSolveCode_length]; exact db_base_add_lt ctx.hbase (by unfold dbOffWtu; decide))
      (db_base_lt ctx.hbase (by decide)) hpq7 (by rw [hx1_7])
      (by rw [hrq7 .x10 (by decide), hx10_6, hinv5.hs6])
      (fun r col hrc hcol => by rw [hW_q7 r col hrc hcol]; exact hW_bnd r col hrc hcol)
  obtain ⟨rs4, hfull4⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_wtu dualWtuSolveCode_preservesSp rs4_m hcs4
  have hscr_le : wc.scratchWords ≤ c.subScratchWords := le_max_left _ _
  have hhw : halfWordsFor (colUpperCount k_out) ≤ halfWordsFor (colUpperCount c.k) := halfWordsFor_mono (colUpperCount_mono hkt)
  have hinv_s4 := hinv7.preserve ctx hmod4
    (fun a ha => by
      unfold WtuMem.ModRange at ha; dsimp only [wm, wc, DualBCompressCfg.wtuCfg, WtuCfg.L_inv] at ha
      rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · right; right; right; left; unfold DualBCompressCfg.L_inv at hkk_inv ⊢; exact ⟨h1', by omega⟩
      · right; right; right; right; left; exact ⟨h1', by omega⟩
      · right; right; right; right; right; right; right; right; right
        dsimp only [wc, DualBCompressCfg.wtuCfg] at hscr_le; unfold DualBCompressMem.subScrPtr DualBCompressCfg.workWords at *; exact ⟨by omega, by omega⟩)
    (fun a ⟨h1', h2'⟩ ha => by
      unfold WtuMem.ModRange at ha; dsimp only [wm, wc, DualBCompressCfg.wtuCfg, WtuCfg.L_inv] at ha
      rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases ctx.hm.hdisj_T_w with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> unfold DualBCompressCfg.L_inv at * <;> omega
      · rcases ctx.hm.hdisj_U_w with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega
      · unfold DualBCompressMem.subScrPtr at h3; omega)
    (fun r hr _ _ _ _ _ => hfull4 r hr)
  have hW_congr : ∀ r col, r ≤ col → col < k_out → wtuPairRef c.w_inv (fun r col => getS q7 (wm.wEntry wc r col) wc.L_inv) r col = wtuPairRef c.w_inv (dualBRefW c m s0 s0_rel) r col :=
    fun r col hrc hcol => wtuPairRef_congr hW_q7 hrc hcol
  have r1_7 := (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
  have rq_all := (((((((rq0.thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo (rq5a.thenDo rq5b)).thenDo rq6).thenDo rq7)
  have hrun := (((GuardedRunsLe.of_exact r1_7).thenDo ru1).thenDo (GuardedRunsLe.of_exact rq_all)).thenDo rs4
  have hkeep_q7 : ∀ r, r = .x18 ∨ r = .x19 ∨ r = .x20 → q7.getReg r = s3.getReg r := fun r hr => by
    rcases hr with rfl | rfl | rfl <;>
      exact (hrq7 _ (by decide)).trans ((hrq6 _ (by decide)).trans ((hrq5b _).trans ((hrq5a _ (by decide)).trans ((hrq4 _ (by decide)).trans ((hrq3 _ (by decide)).trans ((hrq2 _ (by decide)).trans ((hrq1 _ (by decide)).trans ((hrq0 _).trans (hkeep_u1 _ (by tauto))))))))))
  refine ⟨s4, hrun.mono (by omega) (by omega), hps4, hinv_s4,
    (hfull4 .x18 (Or.inr (by decide))).trans ((hkeep_q7 .x18 (Or.inl rfl)).trans hs2),
    (hfull4 .x19 (Or.inr (by decide))).trans ((hkeep_q7 .x19 (Or.inr (Or.inl rfl))).trans hs3),
    (hfull4 .x20 (Or.inr (by decide))).trans ((hkeep_q7 .x20 (Or.inr (Or.inr rfl))).trans hs4),
    fun i hi => getU_congr fun w hw => ?_,
    fun i j hij hj => by
      have h := hT_s4 i j hij hj; dsimp only [WtuMem.tEntry, wm, wc, DualBCompressCfg.wtuCfg, WtuCfg.L_inv] at h
      rw [h]; unfold wtuTRef; exact congrArg Prod.fst (hW_congr i j hij hj),
    by dsimp only [wm, wc, DualBCompressCfg.wtuCfg] at hU_s4; rw [hU_s4]; ext i j
       change wtuURef c.w_inv (fun r col => getS q7 (wm.wEntry wc r col) wc.L_inv) i.val j.val =
         wtuURef c.w_inv (dualBRefW c m s0 s0_rel) i.val j.val
       by_cases hij : i.val ≤ j.val
       · unfold wtuURef; exact congrArg Prod.snd (hW_congr i.val j.val hij j.isLt)
       · unfold wtuURef; rw [wtuPairRef_of_gt _ _ (by omega), wtuPairRef_of_gt _ _ (by omega)]⟩
  -- Prove `d_use[i]` untouched by Stages 3A & 3B
  have hkd_n : (a_act + k_out) * c.L_D ≤ c.n * c.L_D := Nat.mul_le_mul_right c.L_D (by have := ctx.hc.hak_le_n; omega)
  have hi_le : (i + 1) * c.L_D ≤ k_out * c.L_D := Nat.mul_le_mul_right c.L_D hi; rw [Nat.succ_mul] at hi_le
  have hkd_le : k_out * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D hkt
  rcases ctx.hc.hcap_flag with hc0 | hc1
  · dsimp only [d_use]; simp only [hc0, ↓reduceIte]
    rw [dSub_entry_eq, show m.D_base + 8 * ((a_act + i) * c.L_D) + 8 * w = m.D_base + 8 * ((a_act + i) * c.L_D + w) by omega]
    have hlt : (a_act + i) * c.L_D + w < c.n * c.L_D := by rw [Nat.add_mul] at hkd_n ⊢; omega
    exact (hinv_s4.d_rdW ctx hlt).trans (inv.d_rdW ctx hlt).symm
  · dsimp only [d_use]; simp only [hc1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    have hlt64_d : m.d_cap_buf + 8 * (i * c.L_D) + 8 * w < 2 ^ 64 := by have := (ctx.hm.hdcap hc1).lt_pow64; omega
    rw [hmod4.rdW_eq hlt64_d (by
          unfold WtuMem.ModRange; dsimp only [wm, wc, DualBCompressCfg.wtuCfg, WtuCfg.L_inv]
          intro h; rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rcases ctx.hm.hdisj_dcap_T hc1 with hd | hd <;> unfold DualBCompressCfg.L_inv at * <;> omega
          · rcases ctx.hm.hdisj_dcap_U hc1 with hd | hd <;> omega
          · rcases ctx.hm.hdisj_dcap_w hc1 with hd | hd <;> (try unfold DualBCompressCfg.workWords at hd) <;> dsimp only [wc, DualBCompressCfg.wtuCfg] at hscr_le <;> unfold DualBCompressMem.subScrPtr at * <;> omega),
        hmem_q7_u1.rdW_eq hlt64_d (by rcases ctx.hm.hdisj_dcap_w hc1 with hd | hd <;> [left; right] <;> unfold DualBCompressMem.subDescPtr at * <;> (try unfold DualBCompressCfg.workWords at hd) <;> omega),
        hmem_u1.rdW_eq hlt64_d (by rcases ctx.hm.hdisj_dcap_W hc1 with hd | hd <;> [left; right] <;> omega)]
    unfold rdW MachineState.getMem; rw [hm7_3]

end Compressor.Adapters
